/-
`compile_program` (`0x404c90`): the code, the frame, the stack probe, the nesting error, and
helpers (the source's NUL-free prefix, a fresh top-level `FnState`, `rep stosq` over any bytes).
-/
import SafeJIT.X86.Sep.CompFDA
import SafeJIT.X86.Sep.CompStiWS
import SafeJIT.X86.Sep.CompTok
import SafeJIT.X86.Sep.Intf.CompProg
import SafeJIT.X86.Sep.Intf.CompStmtG

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std
open Em

def xcpCode : List Byte :=
  [0x55, 0x53, 0x4c, 0x8d, 0x9c, 0x24, 0x00, 0xa0, 0xff, 0xff, 0x48, 0x81, 0xec, 0x00, 0x10, 0x00,
   0x00, 0x48, 0x83, 0x0c, 0x24, 0x00, 0x4c, 0x39, 0xdc, 0x75, 0xef, 0x48, 0x81, 0xec, 0x58, 0x01,
   0x00, 0x00, 0x31, 0xed, 0xb9, 0x0e, 0x00, 0x00, 0x00, 0x48, 0x89, 0xe8, 0x48, 0x89, 0xfa, 0x48,
   0x8d, 0x7c, 0x24, 0x50, 0x48, 0xc7, 0x44, 0x24, 0x4c, 0x00, 0x00, 0x00, 0x00, 0x48, 0x8d, 0x9c,
   0x24, 0xc0, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
   0x00, 0x66, 0x48, 0x0f, 0x6e, 0xc2, 0xba, 0x88, 0x60, 0x00, 0x00, 0xf3, 0x48, 0xab, 0x66, 0x0f,
   0x6c, 0xc0, 0x48, 0x89, 0x74, 0x24, 0x40, 0x48, 0x89, 0xdf, 0x48, 0x89, 0x35, 0xc7, 0x85, 0x02,
   0x00, 0x31, 0xf6, 0x0f, 0x29, 0x44, 0x24, 0x30, 0xc7, 0x44, 0x24, 0x48, 0x01, 0x00, 0x00, 0x00,
   0xe8, 0x1b, 0x60, 0x00, 0x00, 0xbf, 0x88, 0x00, 0x00, 0x00, 0xe8, 0x41, 0x14, 0x00, 0x00, 0x48,
   0x8d, 0x74, 0x24, 0x30, 0x48, 0x8d, 0x78, 0x08, 0x48, 0x89, 0x84, 0x24, 0xc8, 0x00, 0x00, 0x00,
   0x48, 0x83, 0xe7, 0xf8, 0x48, 0xc7, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0xc7, 0x80, 0x80, 0x00,
   0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x48, 0x29, 0xf8, 0x8d, 0x88, 0x88, 0x00, 0x00, 0x00, 0x48,
   0x89, 0xe8, 0xc1, 0xe9, 0x03, 0xf3, 0x48, 0xab, 0x48, 0x89, 0xe7, 0x48, 0x8b, 0x84, 0x24, 0xc8,
   0x00, 0x00, 0x00, 0x48, 0xc7, 0x40, 0x08, 0xe6, 0x81, 0x41, 0x00, 0xc6, 0x84, 0x24, 0x1c, 0x61,
   0x00, 0x00, 0x01, 0x48, 0xc7, 0x84, 0x24, 0x28, 0x61, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0x48,
   0x89, 0x9c, 0x24, 0xb0, 0x00, 0x00, 0x00, 0xe8, 0xa4, 0xc6, 0xff, 0xff, 0xf3, 0x0f, 0x6f, 0x14,
   0x24, 0xf3, 0x0f, 0x6f, 0x4c, 0x24, 0x10, 0x48, 0x89, 0xe7, 0xf3, 0x0f, 0x6f, 0x44, 0x24, 0x20,
   0x48, 0x8d, 0x74, 0x24, 0x30, 0x0f, 0x29, 0x94, 0x24, 0x80, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x8c,
   0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x84, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x0f, 0x29, 0x54,
   0x24, 0x50, 0x0f, 0x29, 0x4c, 0x24, 0x60, 0x0f, 0x29, 0x44, 0x24, 0x70, 0xe8, 0x5f, 0xc6, 0xff,
   0xff, 0x8b, 0x44, 0x24, 0x64, 0xf3, 0x0f, 0x6f, 0x1c, 0x24, 0xf3, 0x0f, 0x6f, 0x64, 0x24, 0x10,
   0xf3, 0x0f, 0x6f, 0x6c, 0x24, 0x20, 0x8b, 0x4c, 0x24, 0x50, 0x89, 0x05, 0xd0, 0x84, 0x02, 0x00,
   0x0f, 0x29, 0x9c, 0x24, 0x80, 0x00, 0x00, 0x00, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x0f,
   0x29, 0xa4, 0x24, 0x90, 0x00, 0x00, 0x00, 0x0f, 0x29, 0xac, 0x24, 0xa0, 0x00, 0x00, 0x00, 0x85,
   0xc9, 0x74, 0x39, 0x0f, 0x1f, 0x44, 0x00, 0x00, 0x83, 0xc0, 0x01, 0x89, 0x84, 0x24, 0xb8, 0x00,
   0x00, 0x00, 0x3d, 0xe8, 0x03, 0x00, 0x00, 0x7f, 0x37, 0x48, 0x8d, 0x7c, 0x24, 0x30, 0xe8, 0x4d,
   0xf2, 0xff, 0xff, 0x8b, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x8b, 0x54, 0x24, 0x50, 0x83, 0xe8,
   0x01, 0x89, 0x84, 0x24, 0xb8, 0x00, 0x00, 0x00, 0x85, 0xd2, 0x75, 0xcc, 0x48, 0x8d, 0x7c, 0x24,
   0x30, 0xe8, 0xaa, 0xee, 0xff, 0xff, 0x48, 0x81, 0xc4, 0x58, 0x61, 0x00, 0x00, 0x5b, 0x5d, 0xc3,
   0xbf, 0x06, 0x81, 0x41, 0x00, 0x31, 0xc0, 0xe8, 0xe4, 0xc4, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00]

variable [G : EngineGS]

theorem xcp_main_ro : RoHas 0x4181e6#64 (cMsg "<main>" ++ [0]) := by decide +kernel

theorem xcp_code : textCode ⊢ codeAt 0x404c90#64 xcpCode := textCode_code (by decide +kernel)

/-! ## The source: its NUL-free prefix -/

theorem xcp_nul_prefix : ∀ bs : List Byte,
    0 ∉ bs.takeWhile (· ≠ 0) ∧ ∃ r, bs ++ [0] = bs.takeWhile (· ≠ 0) ++ 0 :: r
  | [] => ⟨by simp, [], rfl⟩
  | b :: bs => by
    by_cases hb : b = 0
    · subst hb; exact ⟨by simp, bs ++ [0], by simp⟩
    · obtain ⟨h0, r, hr⟩ := xcp_nul_prefix bs
      have hp : decide (b ≠ 0) = true := by simpa using hb
      refine ⟨?_, r, ?_⟩
      · rw [List.takeWhile_cons_of_pos (p := fun x : Byte => decide (x ≠ 0)) hp]
        simp only [List.mem_cons, not_or]; exact ⟨fun h => hb h.symm, h0⟩
      · rw [List.takeWhile_cons_of_pos (p := fun x : Byte => decide (x ≠ 0)) hp, List.cons_append, hr]; rfl

theorem xcp_nul_prefix_len (bs : List Byte) : (bs.takeWhile (· ≠ 0)).length ≤ bs.length :=
  (List.takeWhile_prefix _).length_le

/-! ## `rep stosq` with RAX = 0 over any bytes -/

/-- The stores of `rep stosq` with RAX = 0 over `dst`. -/
theorem xcp_serves {μ : Mem} {d : Addr} {pd : Perm} {dst : List Byte} {N : Nat}
    (hld : dst.length = 8 * N) (hpr : pd.r = true) (hpw : pd.w = true) (hd : Holds μ d pd dst)
    (hfd : d.toNat + dst.length < 2 ^ 64) :
    ∀ k ≤ N, ∃ μ', Serves μ (stosEvs d 8 0 k) μ' ∧ Writes d dst.length μ μ' ∧
      Holds μ' d pd (rmMix (List.replicate (8 * N) 0) dst (8 * k))
  | 0, _ => ⟨μ, rfl, fun _ _ => rfl, by simpa [rmMix] using hd⟩
  | k + 1, hk => by
    obtain ⟨μ1, h1, hw1, hd1⟩ := xcp_serves hld hpr hpw hd hfd k (by omega)
    have hml : (rmMix (List.replicate (8 * N) 0) dst (8 * k)).length = dst.length := by
      simp [rmMix]; rw [hld]; omega
    have hld' : 8 * k + 8 ≤ (rmMix (List.replicate (8 * N) 0) dst (8 * k)).length := by
      rw [hml, hld]; omega
    refine ⟨μ1.store (d + BitVec.ofNat 64 (8 * k)) 8 0, ?_, ?_, ?_⟩
    · rw [xfd_stosEvs_succ]
      exact rm_serves_append μ1 h1
        ⟨hd1.readable (by rw [hml]; exact hfd) hpr hld',
         hd1.writable (by rw [hml]; exact hfd) hpw hld', rfl⟩
    · intro x hx
      rw [Mem.store_apply, if_neg, hw1 x hx]
      simp only [Mem.inRange, decide_eq_true_eq]
      intro hl
      apply hx (8 * k + (x - (d + BitVec.ofNat 64 (8 * k))).toNat) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact rm_of_sub _ _
    · intro j hj
      have hj' : j < dst.length := by
        simp [rmMix] at hj; rw [hld] at *; omega
      have hjd : j < 2 ^ 64 := by omega
      have hrl : (List.replicate (8 * N) (0 : Byte)).length = dst.length := by simp [hld]
      rw [Mem.store_apply, rmMix_getD hrl hj']
      by_cases hr : 8 * k ≤ j ∧ j < 8 * k + 8
      · rw [if_pos (by simp only [Mem.inRange, decide_eq_true_eq]; rw [rm_sub_toNat d hjd hr.1]; omega),
          hd1 j (by rw [hml]; exact hj'), if_pos (by omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, show j < 8 * N by omega]
      · rw [if_neg, hd1 j (by rw [hml]; exact hj'), rmMix_getD hrl hj']
        · by_cases hjk : j < 8 * k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (by omega)]
        simp only [Mem.inRange, decide_eq_true_eq]
        by_cases hjk : j < 8 * k
        · exact rm_sub_toNat_lt d hjk (by omega)
        · rw [rm_sub_toNat d hjd (by omega)]; omega

theorem xcp_mix_all {dst : List Byte} {N : Nat} (hld : dst.length = 8 * N) :
    rmMix (List.replicate (8 * N) 0) dst (8 * N) = List.replicate (8 * N) 0 := by
  simp [rmMix, hld]


/-- **`rep stosq`** with RAX = 0 over `8 * N` owned bytes of any content. -/
theorem wp_stosq_any {E : CoPset} {Φ : Byte → IP} {f : Regs} {a pc : Addr} {bs : List Byte}
    {d : Addr} {N : Nat} {pd : Perm} {dst : List Byte} (hld : dst.length = 8 * N)
    (hcfg : Cfg f) (hrip : f .RIP = pc) (htx : TextPC pc)
    (hdi : (f .GPR)[Functions.RDI]! = d) (hax : (f .GPR)[Functions.RAX]! = 0)
    (hcx : ((f .GPR)[Functions.RCX]!).toNat = N)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = 0xf3#8)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = 0x48#8)
    (hk2 : (pc + 2 - a).toNat + 1 ≤ bs.length)
    (hv2 : leBytes 1 (fun j => bs.getD ((pc + 2 - a).toNat + j) 0) = 0xab#8)
    (hpr : pd.r = true) (hpw : pd.w = true) :
    ⊢ codeAt a bs -∗ bytesAt d pd dst -∗
      ▷ (bytesAt d pd (List.replicate (8 * N) 0) -∗ ∀ f', ⌜stosPost f f' pc d N⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd H
  have hS : ∀ μ os, (∀ k ∈ [(⟨a, .discard, ⟨true, false, true⟩, bs⟩ : Chunk)], k.Holds μ) →
      Holds μ d pd dst → d.toNat + dst.length < 2 ^ 64 →
      (∀ i < dst.length, UserAddr (d + BitVec.ofNat 64 i)) →
      StepS f μ os fun f' μ' => Writes d dst.length μ μ' ∧
        Holds μ' d pd (List.replicate (8 * N) 0) ∧ stosPost f f' pc d N := by
    intro μ os hk hd hfd hud
    have hc : (codeSeg a bs).loaded μ := (hk _ (.head _)).1
    refine stepS_cycle (not_atSyscall_of hrip (code_fetch hc hw hk0 hv0).1 (by decide))
      (fun orc => cycle_rep_stos_q f pc orc hcfg hrip htx fun k hk =>
        (by rw [hdi]; exact (hud (8 * k) (by omega)).canonical)) ?_
    rintro f' evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    rw [hdi, hax, hcx] at h10
    rw [hdi, hcx] at h3
    obtain ⟨μ', hs, hw', hd'⟩ := xcp_serves hld hpr hpw hd hfd N (Nat.le_refl _)
    rw [xcp_mix_all hld] at hd'
    refine ⟨μ', ?_, hw', hd', ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    rw [h10]
    refine rm_serves_append μ ?_ hs
    exact serves_cons_ifetch (code_fetch hc hw hk0 hv0).1 (code_fetch hc hw hk0 hv0).2 <|
      serves_cons_ifetch (code_fetch hc hw hk1 hv1).1 (code_fetch hc hw hk1 hv1).2 <|
      serves_cons_ifetch (code_fetch hc hw hk2 hv2).1 (code_fetch hc hw hk2 hv2).2 rfl
  iapply (wp_cycle_w [⟨a, .discard, ⟨true, false, true⟩, bs⟩] d pd _ _ (by simp [hld]) hS) $$ [Hc] Hd
  · simp only [chunks]; isplitl [Hc]
    · iexact Hc
    · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

/-! ## The stack probe -/

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The probe loop at `0x404c9a`, `k` pages above its end `b + 344` (the frame is the 3115
words at `b`). -/
theorem xcp_probe {E : CoPset} {Φ : Byte → IP} {b : Addr} (hb : b.toNat + 24920 < 2 ^ 64) :
    ∀ (k : Nat), 1 ≤ k → k ≤ 6 → ∀ {f : Regs}, Cfg f → f .RIP = 0x404c9a#64 →
    (f .GPR)[4]! = b + BitVec.ofNat 64 (344 + 4096 * k) → (f .GPR)[11]! = b + 344#64 →
    ⊢ codeAt 0x404c90#64 xcpCode -∗ slots b 3115 -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x404cab#64 ∧ (f' .GPR)[4]! = b + 344#64 ∧
          ∀ i, i ≠ 4 → (f' .GPR)[i]! = (f .GPR)[i]!⌝ -∗
        slots b 3115 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ k ih =>
  intro _ hk6 f hcfg hrip h4 h11
  iintro #Hc S K
  ihave ⟨Sl, ⟨%w, Sw⟩, Sr⟩ := slots_pick (a := b) (b := b + BitVec.ofNat 64 (344 + 4096 * k))
    (c := b + BitVec.ofNat 64 (344 + 4096 * k) + 8) (43 + 512 * k) (3115 - (43 + 512 * k) - 1)
    (by omega) (by rw [show 8 * (43 + 512 * k) = 344 + 4096 * k by omega]) rfl $$ S
  generalize hG0 : f .GPR = Gr at *
  xstep Hc
  have hsp' : Gr[4]! - 4096#64 = b + BitVec.ofNat 64 (344 + 4096 * k) := by
    rw [h4]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hsp : (f .GPR)[4]! = b + BitVec.ofNat 64 (344 + 4096 * k) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hsp'
  rw [ptsN_eq_bytes 8 _ w]
  xstep Hc with Sw writes (bytesOf 8 (w ||| 0#64)) (v := w)
  all_goals try (rw [hsp'])
  all_goals try mside
  rw [BitVec.or_zero]
  ihave Sw := ptsN_of_bytes $$ Sw
  obtain ⟨J, hJ⟩ : ∃ J, J = 3115 - (43 + 512 * k) - 1 := ⟨_, rfl⟩
  rw [← hJ]
  ihave S : slots b 3115 $$ [Sl Sw Sr]
  · rw [show 3115 = (43 + 512 * k) + (J + 1) by omega]
    iapply (slots_split (b := b + BitVec.ofNat 64 (344 + 4096 * k)) _ _
      (by rw [show 8 * (43 + 512 * k) = 344 + 4096 * k by omega])).2
    iframe Sl
    iapply slots_succ.2
    isplitl [Sw]
    · iexists w; iexact Sw
    · iexact Sr
  xstep Hc
  xstep Hc
  have h11' : (f .GPR)[11]! = b + 344#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne]; exact h11
  have h4n : (f .GPR)[4]! = b + BitVec.ofNat 64 (344 + 4096 * k) := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self]; exact hsp'
  have hrest : ∀ i, i ≠ 4 → (f .GPR)[i]! = Gr[i]! := by
    intro i hi; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
  rw [hsp', h11, show b + BitVec.ofNat 64 (344 + 4096 * k) - (b + 344#64) =
    BitVec.ofNat 64 (4096 * k) by bv_omega] at hrip
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp at hrip
    have h4' : (f .GPR)[4]! = b + 344#64 := by rw [h4n]
    iapply K $$ %f %⟨hcfg, hrip, h4', hrest⟩ S
  · have hne : BitVec.ofNat 64 (4096 * k) ≠ 0 := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    rw [(beq_eq_false_iff_ne).mpr hne, if_pos (by decide)] at hrip
    iapply (ih (by omega) (by omega) hcfg hrip h4n h11') $$ Hc S
    iintro %f' %⟨hc', hr', h4'', hi'⟩ S
    iapply K $$ %f' %⟨hc', hr', h4'', fun i hi => by rw [hi' i hi]; exact hrest i hi⟩ S

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- A zeroed `FnState` (but for `last_op = prev_op = -1` and `top_level = b`) is a fresh one. -/
theorem xcp_fs_init_b (s : Addr) (k : Nat) (b : BitVec 8) :
    bytesAt (s + 16#64) rwPerm (List.replicate 24652 0) ∗ ptsN (s + 24668#64) (.own 1) rwPerm 1 b ∗
      bytesAt (s + 24669#64) rwPerm (List.replicate 11 0) ∗
      ptsN (s + 24680#64) (.own 1) rwPerm 8 18446744073709551615#64 ∗
      bytesAt (s + 24688#64) rwPerm (List.replicate 24 0) ⊢
    emAt s (e0 k) ∗ csAt s [] 0 ∗ lcAt s [] 0 ∗ tlAt s b ∗ lpAt s [] ∗ fsPad s := by
  iintro ⟨Z, F668, Z3, M, Z2⟩
  ihave ⟨F16, Z⟩ := zcut (a := s + 16#64) (b := s + 24#64) 8 24644 (by bv_omega) $$ Z
  ihave ⟨F24, Z⟩ := zcut (a := s + 24#64) (b := s + 28#64) 4 24640 (by bv_omega) $$ Z
  ihave ⟨F28, Z⟩ := zcut (a := s + 28#64) (b := s + 32#64) 4 24636 (by bv_omega) $$ Z
  ihave ⟨F32, Z⟩ := zcut (a := s + 32#64) (b := s + 40#64) 8 24628 (by bv_omega) $$ Z
  ihave ⟨F40, Z⟩ := zcut (a := s + 40#64) (b := s + 48#64) 8 24620 (by bv_omega) $$ Z
  ihave ⟨F48, Z⟩ := zcut (a := s + 48#64) (b := s + 52#64) 4 24616 (by bv_omega) $$ Z
  ihave ⟨F52, Z⟩ := zcut (a := s + 52#64) (b := s + 56#64) 4 24612 (by bv_omega) $$ Z
  ihave ⟨F56, Z⟩ := zcut (a := s + 56#64) (b := s + 57#64) 1 24611 (by bv_omega) $$ Z
  ihave ⟨P57, Z⟩ := zcut (a := s + 57#64) (b := s + 64#64) 7 24604 (by bv_omega) $$ Z
  ihave ⟨F64, Z⟩ := zcut (a := s + 64#64) (b := s + 72#64) 8 24596 (by bv_omega) $$ Z
  ihave ⟨F72, Z⟩ := zcut (a := s + 72#64) (b := s + 76#64) 4 24592 (by bv_omega) $$ Z
  ihave ⟨F76, Z⟩ := zcut (a := s + 76#64) (b := s + 80#64) 4 24588 (by bv_omega) $$ Z
  ihave ⟨ZL, Z⟩ := (zeros_split (a := s + 80#64) (b := s + 24656#64) 24588 24576 (by omega)
    (by bv_omega)).1 $$ Z
  ihave ⟨F656, Z⟩ := zcut (a := s + 24656#64) (b := s + 24660#64) 4 8 (by bv_omega) $$ Z
  ihave ⟨F660, Z⟩ := zcut (a := s + 24660#64) (b := s + 24664#64) 4 4 (by bv_omega) $$ Z
  ihave F664 := zeros_ptsN 4 $$ Z
  ihave ⟨P669, Z3⟩ := zcut (a := s + 24669#64) (b := s + 24672#64) 3 8 (by bv_omega) $$ Z3
  ihave F672 := zeros_ptsN 8 $$ Z3
  ihave ⟨F688, Z2⟩ := zcut (a := s + 24688#64) (b := s + 24692#64) 4 20 (by bv_omega) $$ Z2
  ihave ⟨P692, Z2⟩ := zcut (a := s + 24692#64) (b := s + 24696#64) 4 16 (by bv_omega) $$ Z2
  ihave ⟨I0, Z2⟩ := zcut (a := s + 24696#64) (b := s + 24704#64) 8 8 (by bv_omega) $$ Z2
  ihave ⟨I8, I12⟩ := zcut (a := s + 24704#64) (b := s + 24708#64) 4 4 (by bv_omega) $$ Z2
  ihave I12 := zeros_ptsN 4 $$ I12
  ihave ⟨M0, M4⟩ := cs_split8 _ _ $$ M
  ihave ZL := zeros_slots 3072 _ $$ ZL
  isplitl [F16 F24 F28 F32 F40 F48 F52 F56 M0 M4 F688]
  · unfold emAt bufAt
    isplitr; · ipureintro; simp [e0]
    isplitl [F16 F24 F28 F32 F40]
    · iexists 0, 0, 0, 0
      isplitr; · ipureintro; simp [e0]
      isplitl [F16]; · iexact F16
      isplitl [F24]; · iapply ptsN_cong rfl (by rfl) $$ F24
      isplitl [F28]; · iapply ptsN_cong rfl (by rfl) $$ F28
      isplitl [F32]; · iexact F32
      isplitl [F40]; · iexact F40
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0])
      isplitl; · iapply gbuf_nil0' rfl rfl (by simp [e0, halfsBytes])
      iapply gbuf_nil0' rfl rfl (by simp [e0])
    isplitl [F48]; · iapply ptsN_cong rfl (by rfl) $$ F48
    isplitl [F52]; · iapply ptsN_cong rfl (by rfl) $$ F52
    isplitl [F56]; · iapply ptsN_cong rfl (by rfl) $$ F56
    isplitl [M0]; · iapply ptsN_cong rfl (by simp only [e0]; decide) $$ M0
    isplitl [M4]; · iapply ptsN_cong (by bv_omega) (by simp only [e0]; decide) $$ M4
    iapply ptsN_cong rfl (by rfl) $$ F688
  isplitl [F64 F72 F76 I0 I8 I12]
  · unfold csAt
    isplitr [I0 I8 I12]
    rotate_left
    · unfold icTab; iexists 0, 0, []
      isplitr; · ipureintro; simp
      isplitl [I0]; · iexact I0
      isplitl [I8]; · iapply ptsN_cong rfl (by rfl) $$ I8
      isplitl [I12]; · iapply ptsN_cong rfl (by rfl) $$ I12
      isplitl
      · iapply gbuf_nil0' rfl rfl (by simp [icsBytes])
      · imodintro; iapply BigSepL.bigSepL_nil.2; iempintro
    unfold csAt0
    iexists 0, 0
    isplitr; · ipureintro; simp
    isplitl [F64]; · iexact F64
    isplitl [F72]; · iapply ptsN_cong rfl (by rfl) $$ F72
    isplitl [F76]; · iapply ptsN_cong rfl (by rfl) $$ F76
    isplitl; · iapply gbuf_nil0' rfl rfl (by simp [wordsBytes])
    imodintro; simp; ipureintro; trivial
  isplitl [ZL F656 F660 F664]
  · unfold lcAt
    isplitr; · ipureintro; simp [LocOk]
    isplitr; · simp [locArr]; ipureintro; trivial
    isplitl [ZL]; · iapply slots_mvk (by simp [lcE]) rfl $$ ZL
    isplitl [F656]; · iapply ptsN_cong rfl (by rfl) $$ F656
    isplitl [F660]; · iapply ptsN_cong rfl (by rfl) $$ F660
    isplitl [F664]; · iexists _; iexact F664
    imodintro; simp; ipureintro; trivial
  isplitl [F668]; · iexact F668
  isplitl [F672]
  · unfold lpAt lpChain; iexists 0; iframe F672; ipureintro; rfl
  unfold fsPad
  ihave P57 := fs_pany $$ P57
  ihave P669 := fs_pany $$ P669
  ihave P692 := fs_pany $$ P692
  iframe

/-- A token, with a persistent way to rebuild it from its bytes anywhere. -/
theorem xcp_tk_dup {a src : Addr} {bs : List Byte} {t : Tok} :
    tokAtX a src bs t ⊢ iprop(∃ L : List Byte, ⌜L.length = 48⌝ ∗ bytesAt a rwPerm L ∗
      □ (∀ b, bytesAt b rwPerm L -∗ tokAtX b src bs t)) := by
  refine tokAtX_eq.1.trans ?_
  iintro ⟨%hb, K, ⟨%p1, P1⟩, X, Ln, Li, Nm, St, Sl, ⟨%p2, P2⟩, #D⟩
  iexists tkB t src p1 p2
  isplitr
  · ipureintro; exact tkB_length t src p1 p2
  isplitl [K P1 X Ln Li Nm St Sl P2]
  · iapply (tkB_split t src p1 p2 a).2
    iframe
  imodintro
  iintro %b H
  ihave ⟨K, P1, X, Ln, Li, Nm, St, Sl, P2⟩ := (tkB_split t src p1 p2 b).1 $$ H
  iapply tokAtX_eq.2
  isplitr
  · ipureintro; exact hb
  iframe K
  isplitl [P1]
  · iexists _; iexact P1
  iframe X Ln Li Nm St Sl
  isplitl [P2]
  · iexists _; iexact P2
  iexact D

/-! ## The frame

`X` = the entry RSP; the body runs at `R = X - 24936`: the token buffer at `R`, the compiler
`c` at `X - 24888` and the `FnState` `s` at `X - 24744`. -/

/-- What `compile_program` returns with. -/
abbrev xcpPost (G0 : Vector (BitVec 64) 16) : Regs → IP := fun f' =>
  iprop(□ valOk (objTag ||| (f' .GPR)[0]!) ∗ slots (G0[4]! - BitVec.ofNat 64 (8 * cpW)) cpW ∗
    rtWorld ∗ globalsInv ∗ joinSt 0)

/-- `compile_program`'s frame: the saved registers, the padding, the return address and the
continuation. -/
abbrev xcpB (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm)
    (G0 : Vector (BitVec 64) 16) : IP :=
  iprop(bytesAt (G0[4]! - 8) rwPerm (bytesOf 8 G0[5]!) ∗
    bytesAt (G0[4]! - 16) rwPerm (bytesOf 8 G0[3]!) ∗ slots (G0[4]! - 32) 2 ∗
    bytesQ G0[4]! dq' pm' (qword ra) ∗ retK E Φ G0[4]! ra dq' pm' G0 (xcpPost G0))

/-- The stack below `compile_program`'s frame (the callees' stack). -/
abbrev xcpLo (G0 : Vector (BitVec 64) 16) : IP :=
  slots (G0[4]! - BitVec.ofNat 64 (8 * cpW)) (cpW - 3117)

/-- The callees' stack, with `m` words for a callee below its return address `X - 24944`. -/
theorem xcp_lo_open {G0 : Vector (BitVec 64) 16} (m : Nat) (hm : m + 1 ≤ cpW - 3117)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) {a : Addr}
    (ha : a = G0[4]! - 24944 - BitVec.ofNat 64 (8 * m)) :
    xcpLo G0 ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * cpW)) (cpW - 3117 - 1 - m) ∗
      slots a m ∗ slots (G0[4]! - 24944) 1 := by
  subst ha
  have hc : cpW = 2000000 := rfl
  rw [hc] at hm hsl ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 2000000 - 3117 - 1 - m := ⟨_, rfl⟩
  unfold xcpLo
  rw [hc, ← hK, show 2000000 - 3117 = K + m + 1 by omega]
  iintro H
  ihave ⟨H, H1⟩ := (slots_split (b := G0[4]! - 24944) (K + m) 1 (by bv_omega)).1 $$ H
  ihave ⟨H, H2⟩ := (slots_split (b := G0[4]! - 24944 - BitVec.ofNat 64 (8 * m)) K m
    (by bv_omega)).1 $$ H
  iframe

theorem xcp_lo_close {G0 : Vector (BitVec 64) 16} (m : Nat) (hm : m + 1 ≤ cpW - 3117)
    (hsl : 8 * cpW ≤ G0[4]!.toNat) {a : Addr}
    (ha : a = G0[4]! - 24944 - BitVec.ofNat 64 (8 * m)) :
    ⊢ slots (G0[4]! - BitVec.ofNat 64 (8 * cpW)) (cpW - 3117 - 1 - m) -∗
      slots a m -∗ slots (G0[4]! - 24944) 1 -∗ xcpLo G0 := by
  subst ha
  have hc : cpW = 2000000 := rfl
  rw [hc] at hm hsl ⊢
  obtain ⟨K, hK⟩ : ∃ K, K = 2000000 - 3117 - 1 - m := ⟨_, rfl⟩
  unfold xcpLo
  rw [hc, ← hK, show 2000000 - 3117 = K + m + 1 by omega]
  iintro H H2 H1
  ihave H := slots_cat K m (by bv_omega) $$ H H2
  iapply slots_cat (K + m) 1 (by bv_omega) $$ H H1

/-- The compiler `c` (at `sp + 0x30`). -/
abbrev xcpC (G0 : Vector (BitVec 64) 16) : Addr := G0[4]! - 24888

/-- The top-level `FnState` (`c.fs`, at `sp + 0xc0`). -/
abbrev xcpS (G0 : Vector (BitVec 64) 16) : Addr := G0[4]! - 24744

/-- The callee-saved registers `compile_program`'s body keeps: R12–R15. -/
def XcpG (G0 Gr : Vector (BitVec 64) 16) : Prop :=
  Gr[12]! = G0[12]! ∧ Gr[13]! = G0[13]! ∧ Gr[14]! = G0[14]! ∧ Gr[15]! = G0[15]!

theorem XcpG.set {G0 Gr : Vector (BitVec 64) 16} (h : XcpG G0 Gr)
    {j : Nat} (hj : j ≠ 12 ∧ j ≠ 13 ∧ j ≠ 14 ∧ j ≠ 15) (v : BitVec 64) :
    XcpG G0 (Gr.set! j v) := by
  obtain ⟨a12, a13, a14, a15⟩ := hj
  obtain ⟨h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [vector_set!_getElem!_ne _ _ _ _ a12, vector_set!_getElem!_ne _ _ _ _ a13,
      vector_set!_getElem!_ne _ _ _ _ a14, vector_set!_getElem!_ne _ _ _ _ a15] <;>
    assumption

theorem XcpG.ret {G0 Gr G' : Vector (BitVec 64) 16} (h : XcpG G0 Gr)
    (hk : ∀ i ∈ calleeSaved, G'[i]! = Gr[i]!) : XcpG G0 G' := by
  obtain ⟨h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hk _ (by decide)] <;> assumption

set_option hygiene false in
/-- `XcpG` after steps writing only scratch registers. -/
macro "xcpg" : tactic => `(tactic| (rw [hgpr]; repeat (first | assumption |
  refine XcpG.set ?_ (by decide) _)))

/-- What the body of `compile_program` carries besides the top-level function's `pStX`. -/
abbrev xcpR (E : CoPset) (Φ : Byte → IP) (ra : Addr) (dq' : DFrac) (pm' : Perm) (fa : Addr)
    (G0 : Vector (BitVec 64) 16) (p : Addr) : IP :=
  iprop(xcpB E Φ ra dq' pm' G0 ∗ xcpLo G0 ∗ slots (G0[4]! - 24936) 6 ∗
    word4 (xcpC G0 + 28#64) ∗ word4 (xcpC G0 + 140#64) ∗
    ptsN (xcpS G0) (.own 1) rwPerm 8 0 ∗ ptsN (xcpS G0 + 8#64) (.own 1) rwPerm 8 p ∗
    fnFresh p 0x4181e6#64 0 ∗ tlAt (xcpS G0) 1#8 ∗ lpAt (xcpS G0) [] ∗ fsPad (xcpS G0) ∗
    rtWorld ∗ globalsInv ∗ cpVarsF fa ∗ nestAt (xcpC G0) 0 ∗ cxX (xcpC G0))

set_option maxRecDepth 200000 in
/-- The compiler struct, done with, is its 18 stack slots again. -/
theorem xcp_c_close {c src : Addr} {bs : List Byte} {o : Nat} {ln : BitVec 32} {t1 t2 : Tok}
    {s : Addr} {n : Nat} :
    cxX c ∗ lxAt c src bs o ln ∗ word4 (c + 28#64) ∗ tokAtX (c + 32#64) src bs t1 ∗
      tokAtX (c + 80#64) src bs t2 ∗ ptsN (c + 128#64) (.own 1) rwPerm 8 s ∗ nestAt c n ∗
      word4 (c + 140#64) ⊢ slots c 18 := by
  unfold cxX lxAt nestAt
  iintro ⟨⟨⟨%a, A⟩, ⟨%b, B⟩⟩, ⟨-, P, L⟩, W28, T1, T2, S, N, W140⟩
  ihave ⟨%L1, %hL1, T1, -⟩ := tkX_open $$ T1
  ihave ⟨%L2, %hL2, T2, -⟩ := tkX_open $$ T2
  ihave T1 := anyBytes_of hL1 $$ T1
  ihave T2 := anyBytes_of hL2 $$ T2
  ihave H := fs_pany $$ A
  ihave H := fs_papp (a := c) (b := c + 8#64) 8 8 (by bv_omega) $$ [H P]; · iframe
  ihave H := fs_papp (a := c) (b := c + 16#64) 16 8 (by bv_omega) $$ [H B]; · iframe
  ihave H := fs_papp (a := c) (b := c + 24#64) 24 4 (by bv_omega) $$ [H L]; · iframe
  ihave H := fs_eapp (a := c) (b := c + 28#64) 28 4 (by bv_omega) $$ [H W28]; · iframe
  ihave H := fs_aapp (a := c) (b := c + 32#64) 32 48 (by bv_omega) $$ [H T1]; · iframe
  ihave H := fs_aapp (a := c) (b := c + 80#64) 80 48 (by bv_omega) $$ [H T2]; · iframe
  ihave H := fs_papp (a := c) (b := c + 128#64) 128 8 (by bv_omega) $$ [H S]; · iframe
  ihave H := fs_papp (a := c) (b := c + 136#64) 136 4 (by bv_omega) $$ [H N]; · iframe
  ihave H := fs_eapp (a := c) (b := c + 140#64) 140 4 (by bv_omega) $$ [H W140]; · iframe
  iapply fs_any_slots 18 rfl $$ H

variable [SafeJIT.Holds SafeJIT.X86.Sep.syntax_error_lit.Stmt]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 16000000 in
/-- The nesting error (`0x404e60`, unreachable: the nesting is 1 there). -/
theorem xcp_err {E : CoPset} {Φ : Byte → IP} {pm : Perm} {fa : Addr} {fn : List Byte}
    {G0 : Vector (BitVec 64) 16} (hal : G0[4]!.toNat % 16 = 8) (hsl : 8 * cpW ≤ G0[4]!.toNat)
    {f : Regs} (hcfg : Cfg f) (hrip : f .RIP = 0x404e60#64) (h4 : (f .GPR)[4]! = G0[4]! - 24936) :
    ⊢ codeAt 0x404c90#64 xcpCode -∗ □ cCtx pm fa fn -∗ □ Φ 1 -∗ cpVarsF fa -∗ xcpLo G0 -∗
      rtWorld -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ HV Lo HW
  have hc : cpW = 2000000 := rfl
  ihave ⟨-, Hsp, S1⟩ := xcp_lo_open 224 (by rw [hc]; omega) hsl (a := G0[4]! - 24944 - 1792)
    (by bv_omega) $$ Lo
  rw [hc] at hsl
  ihave ⟨⟨%w0, S0⟩, -⟩ := slots_succ.1 $$ S1
  rw [ptsN_eq_bytes 8 (G0[4]! - 24944) w0]
  generalize hG : f .GPR = Gr at *
  xstep Hc
  xstep Hc
  have s6 := hgpr
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x404e6c#64 := ⟨_, rfl⟩
  xstep Hc with S0 writes (bytesOf 8 ra1)
  all_goals try (rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [s6]; simp (disch := decide) only [vector_set!_getElem!_ne])
  all_goals try (rw [h4])
  all_goals try (rw [show G0[4]! - (24936 : BitVec 64) - (8 : Addr) = G0[4]! - (24944 : Addr) by bv_omega])
  all_goals try (subst hra1; mside)
  have c4 : (f .GPR)[4]! = G0[4]! - 24944 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_self, vector_set!_getElem!_ne, s6]
    rw [h4]; bv_omega
  have c7 : (f .GPR)[7]! = 0x418106#64 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, s6]
  have M := syntax_error_lit (E := E) (Φ := Φ) (pm := pm) (fa := fa) (fn := fn) hcfg hrip
    (by rw [c4]; bv_omega) (by rw [c4]; bv_omega) (by rw [c7]; exact nest_msg) (by decide)
    (by decide)
  rw [c4] at M
  iapply M $$ HC HV Hsp HW HΦ

end

end SafeJIT.X86.Sep
