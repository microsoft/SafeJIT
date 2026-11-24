/-
`rep movs{b,l}` in the separation logic: copy the bytes `src` (any fraction) over the owned bytes
`dst`, in one step (`wp_movs`). `xstep` handles one data range per step, so these instructions
get their own rule.
-/
import SafeJIT.X86.Sep.StepTac
import SafeJIT.X86.Sep.Lemmas
import SafeJIT.X86.Bridges

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem rm_serves_append {μ' : Mem} : ∀ {μ : Mem} {a b : List MemEv} (μ1 : Mem),
    Serves μ a μ1 → Serves μ1 b μ' → Serves μ (a ++ b) μ'
  | _, [], _, _, h1, h2 => by cases h1; exact h2
  | _, .read .. :: _, _, μ1, h1, h2 => ⟨h1.1, h1.2.1, rm_serves_append μ1 h1.2.2 h2⟩
  | _, .write .. :: _, _, μ1, h1, h2 => ⟨h1.1, h1.2.1, rm_serves_append μ1 h1.2.2 h2⟩

theorem rm_movsEvs_succ (s d : Addr) (n : Nat) (v : Nat → BitVec (8 * n)) (k : Nat) :
    movsEvs s d n v (k + 1) = movsEvs s d n v k ++
      [.read akData (s + BitVec.ofNat 64 (n * k)) n (v k), .write (d + BitVec.ofNat 64 (n * k)) n (v k)] := by
  simp [movsEvs, List.range_succ, List.flatMap_append]

theorem rm_leBytes_extract : ∀ (n : Nat) (g : Nat → Byte) (i : Nat), i < n →
    (leBytes n g).extractLsb' (8 * i) 8 = g i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, g, 0, _ => by
    simp only [leBytes]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj]
  | n + 1, g, i + 1, h => by
    simp only [leBytes]
    rw [← rm_leBytes_extract n (fun j => g (j + 1)) i (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [BitVec.getLsbD_extractLsb', BitVec.getLsbD_cast, BitVec.getLsbD_append, hj,
      show 8 * (i + 1) + j < 8 * (n + 1) by omega, show 8 * i + j < 8 * n by omega,
      show ¬ 8 * (i + 1) + j < 8 by omega, show 8 * (i + 1) + j - 8 = 8 * i + j by omega]
    rw [BitVec.getElem_append]
    simp [show ¬ 8 * (i + 1) + j < 8 by omega, show 8 * (i + 1) + j - 8 = 8 * i + j by omega]

theorem rm_sub_toNat (a : Addr) {j o : Nat} (hj : j < 2 ^ 64) (ho : o ≤ j) :
    (a + BitVec.ofNat 64 j - (a + BitVec.ofNat 64 o)).toNat = j - o := by
  simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

theorem rm_sub_toNat_lt (a : Addr) {j o n : Nat} (hj : j < o) (ho : o + n ≤ 2 ^ 64) :
    ¬ (a + BitVec.ofNat 64 j - (a + BitVec.ofNat 64 o)).toNat < n := by
  simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- `x` within `n` bytes after `y` is `y + t`. -/
theorem rm_of_sub (x y : Addr) : x = y + BitVec.ofNat 64 (x - y).toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

/-- The bytes after `k` iterations. -/
def rmMix (src dst : List Byte) (m : Nat) : List Byte := src.take m ++ dst.drop m

theorem rmMix_getD {src dst : List Byte} {m j : Nat} (hl : src.length = dst.length)
    (hj : j < dst.length) : (rmMix src dst m).getD j 0 = if j < m then src.getD j 0 else dst.getD j 0 := by
  simp only [rmMix, List.getD_eq_getElem?_getD]
  by_cases h : j < m
  · rw [if_pos h, List.getElem?_append_left (by simp; omega)]; simp [h]
  · rw [if_neg h, List.getElem?_append_right (by simp; omega)]
    simp [List.length_take, show min m src.length = m ∨ min m src.length = src.length by omega]
    congr 2; omega

/-- **The `rep movs` memory events** copy `src` over `dst` (disjoint). -/
theorem rm_serves {μ : Mem} {s d : Addr} {ps pd : Perm} {src dst : List Byte} {n N : Nat}
    (hls : src.length = n * N) (hld : dst.length = n * N) (hps : ps.r = true)
    (hpr : pd.r = true) (hpw : pd.w = true) (hs : Holds μ s ps src) (hd : Holds μ d pd dst)
    (hfs : s.toNat + src.length < 2 ^ 64) (hfd : d.toNat + dst.length < 2 ^ 64)
    (hdisj : ∀ i < src.length, ∀ j < dst.length, s + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j) :
    ∀ k ≤ N, ∃ μ', Serves μ (movsEvs s d n (fun i => leBytes n fun j => src.getD (n * i + j) 0) k) μ' ∧
      Writes d dst.length μ μ' ∧ Holds μ' s ps src ∧ Holds μ' d pd (rmMix src dst (n * k))
  | 0, _ => ⟨μ, rfl, fun _ _ => rfl, hs, by simpa [rmMix] using hd⟩
  | k + 1, hk => by
    obtain ⟨μ1, h1, hw1, hs1, hd1⟩ := rm_serves hls hld hps hpr hpw hs hd hfs hfd hdisj k (by omega)
    have hml : (rmMix src dst (n * k)).length = dst.length := by
      simp [rmMix]; rw [hls, hld]; have := Nat.mul_le_mul_left n (show k ≤ N by omega); omega
    have hnk : n * k + n ≤ n * N := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left n hk
    have hm1 : n * (k + 1) = n * k + n := Nat.mul_succ n k
    have hld' : n * k + n ≤ (rmMix src dst (n * k)).length := by rw [hml, hld]; exact hnk
    refine ⟨(μ1.store (d + BitVec.ofNat 64 (n * k)) n
      (leBytes n fun j => src.getD (n * k + j) 0)), ?_, ?_, ?_, ?_⟩
    · rw [rm_movsEvs_succ]
      refine rm_serves_append μ1 h1 ?_
      refine ⟨hs1.load hfs (by omega), ?_, hd1.readable (by rw [hml]; exact hfd) hpr hld',
        hd1.writable (by rw [hml]; exact hfd) hpw hld', rfl⟩
      simpa [accessOk, akIfetch] using hs1.readable hfs hps (by omega : n * k + n ≤ src.length)
    · intro x hx
      rw [Mem.store_apply, if_neg, hw1 x hx]
      simp only [Mem.inRange, decide_eq_true_eq]
      intro hl
      apply hx (n * k + (x - (d + BitVec.ofNat 64 (n * k))).toNat) (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact rm_of_sub _ _
    · intro i hi
      rw [Mem.store_apply, if_neg, hs1 i hi]
      simp only [Mem.inRange, decide_eq_true_eq]
      intro hl
      apply hdisj i hi (n * k + (s + BitVec.ofNat 64 i - (d + BitVec.ofNat 64 (n * k))).toNat)
        (by omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]; exact rm_of_sub _ _
    · intro j hj
      have hj' : j < dst.length := by
        simp [rmMix] at hj; rw [hls, hld] at *; omega
      have hjd : j < 2 ^ 64 := by omega
      rw [Mem.store_apply, rmMix_getD (by omega) hj']
      by_cases hr : n * k ≤ j ∧ j < n * k + n
      · rw [if_pos (by simp only [Mem.inRange, decide_eq_true_eq]; rw [rm_sub_toNat d hjd hr.1]; omega),
          hd1 j (by rw [hml]; exact hj'), rm_sub_toNat d hjd hr.1, if_pos (by omega)]
        simp only [Option.map_some]
        rw [rm_leBytes_extract n _ _ (by omega), show n * k + (j - n * k) = j by omega]
      · rw [if_neg, hd1 j (by rw [hml]; exact hj'), rmMix_getD (by omega) hj']
        · by_cases hjk : j < n * k
          · rw [if_pos hjk, if_pos (by omega)]
          · rw [if_neg hjk, if_neg (by omega)]
        simp only [Mem.inRange, decide_eq_true_eq]
        by_cases hjk : j < n * k
        · exact rm_sub_toNat_lt d hjk (by omega)
        · rw [rm_sub_toNat d hjd (by omega)]; omega

variable [G : EngineGS]

theorem rm_ptsC_ne {a b : Addr} {dq : DFrac} {c d} :
    ⊢ (a ↦ₘ c) -∗ (b ↦ₘ{dq} d) -∗ ⌜a ≠ b⌝ := by
  unfold ptsC; exact ghost_map_elem_ne _ _ _ _ _ _

/-- Owned bytes are disjoint from any other bytes. -/
theorem rm_disj0 {s d : Addr} {dq : DFrac} {ps pd : Perm} {src dst : List Byte} :
    bytesQ s dq ps src ∗ bytesAt d pd dst ⊢
      ⌜∀ i < src.length, ∀ j < dst.length, s + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j⌝ := by
  iintro ⟨Hs, Hd⟩
  iapply pure_forall.2; iintro %i
  iapply pure_forall.2; iintro %hi
  iapply pure_forall.2; iintro %j
  iapply pure_forall.2; iintro %hj
  ihave ⟨Hs1, -⟩ := bytesQ_read src i s hi $$ Hs
  ihave ⟨Hd1, -⟩ := bytesQ_read dst j d hj $$ Hd
  ihave %h := rm_ptsC_ne $$ Hd1 Hs1
  ipureintro; exact fun e => h e.symm

theorem rm_disj {s d : Addr} {dq : DFrac} {ps pd : Perm} {src dst : List Byte} :
    bytesQ s dq ps src ∗ bytesAt d pd dst ⊢
      ⌜∀ i < src.length, ∀ j < dst.length, s + BitVec.ofNat 64 i ≠ d + BitVec.ofNat 64 j⌝ ∗
      (bytesQ s dq ps src ∗ bytesAt d pd dst) :=
  (and_intro rm_disj0 .rfl).trans persistent_and_sep_mp

/-- **`rep movs`**: copy `src` over the owned `dst`, given the bridge lemma `hbr` of the
instruction (with its instruction fetches `pre`, served by the code). -/
theorem wp_movs {E : CoPset} {Φ : Byte → IP} {f : Regs} {a : Addr} {bs : List Byte} (n N : Nat)
    {s d : Addr} {dq : DFrac} {ps pd : Perm} {src dst : List Byte} {pre : List MemEv}
    {preA : List Ans} {Post : Regs → Prop} (hn : 0 < n)
    (hls : src.length = n * N) (hld : dst.length = n * N) (hps : ps.r = true)
    (hpr : pd.r = true) (hpw : pd.w = true)
    (hns : ∀ μ os, (codeSeg a bs).loaded μ → ¬ atSyscall ⟨f, μ, os⟩)
    (hpre : ∀ μ, (codeSeg a bs).loaded μ → Serves μ pre μ)
    (hbr : ∀ (v : Nat → BitVec (8 * n)) orc, (∀ k < N, Canonical (s + BitVec.ofNat 64 (n * k)) ∧
        Canonical (d + BitVec.ofNat 64 (n * k))) →
      TFin (fun _ f' _ evs => Post f' ∧ evs = pre ++ movsEvs s d n v N) orc (preA ++ movsAns n v N)
        f cycle) :
    ⊢ codeAt a bs -∗ bytesQ s dq ps src -∗ bytesAt d pd dst -∗
      ▷ (bytesQ s dq ps src -∗ bytesAt d pd src -∗ ∀ f', ⌜Post f'⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hs Hd H
  ihave ⟨%hdisj, Hs, Hd⟩ := rm_disj $$ [Hs Hd]
  · isplitl [Hs]
    · iexact Hs
    · iexact Hd
  have hS : ∀ μ os, (∀ k ∈ [(⟨a, .discard, ⟨true, false, true⟩, bs⟩ : Chunk), ⟨s, dq, ps, src⟩],
      k.Holds μ) → Holds μ d pd dst → d.toNat + dst.length < 2 ^ 64 →
      (∀ i < dst.length, UserAddr (d + BitVec.ofNat 64 i)) → StepS f μ os fun f' μ' =>
      Writes d dst.length μ μ' ∧ Holds μ' d pd src ∧ Post f' := by
    intro μ os hk hd hfd hud
    have hc : (codeSeg a bs).loaded μ := (hk _ (.head _)).1
    obtain ⟨hs, hfs, hus⟩ := hk _ (.tail _ (.head _))
    refine stepS_cycle (hns μ os hc)
      (fun orc => hbr (fun i => leBytes n fun j => src.getD (n * i + j) 0) orc fun k hk =>
        have : n * k < n * N := Nat.mul_lt_mul_of_pos_left hk hn
        ⟨(hus (n * k) (by simp only at *; omega)).canonical,
         (hud (n * k) (by omega)).canonical⟩) ?_
    rintro f' evs ⟨hp, rfl⟩
    obtain ⟨μ', h1, hw, -, hd'⟩ := rm_serves hls hld hps hpr hpw hs hd hfs hfd hdisj N (Nat.le_refl _)
    have hmix : rmMix src dst (n * N) = src := by
      simp [rmMix, ← hls, ← hld]; omega
    rw [hmix] at hd'
    exact ⟨μ', rm_serves_append μ (hpre μ hc) h1, hw, hd', hp⟩
  iapply (wp_cycle_w [⟨a, .discard, ⟨true, false, true⟩, bs⟩, ⟨s, dq, ps, src⟩] d pd dst src
    (by omega) hS) $$ [Hc Hs] Hd
  · simp only [chunks]; isplitl [Hc]
    · iexact Hc
    · isplitl [Hs]
      · iexact Hs
      · iempintro
  simp only [chunks]
  iintro !> ⟨-, Hs, -⟩ Hd %f' %hp
  iapply H $$ Hs Hd %f' %hp

/-- The registers after `rep movs` with element size `n`. -/
def movsPost (f f' : Regs) (pc s d : Addr) (n N : Nat) : Prop :=
  Cfg f' ∧ f' .RIP = pc + 2 ∧
    f' .GPR = vectorUpdate (vectorUpdate (vectorUpdate (f .GPR)
      Functions.RSI (s + BitVec.ofNat 64 (n * N))) Functions.RDI (d + BitVec.ofNat 64 (n * N)))
      Functions.RCX 0#64 ∧
    f' .ZF = f .ZF ∧ f' .SF = f .SF ∧ f' .PF = f .PF ∧ f' .CF = f .CF ∧ f' .OF = f .OF ∧
    f' .ZMM = f .ZMM

theorem rm_pre {μ : Mem} {a pc : Addr} {bs : List Byte} {b0 b1 : Byte} (h : (codeSeg a bs).loaded μ)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = b0)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = b1) :
    Serves μ [.read (.AK_ifetch ()) pc 1 b0, .read (.AK_ifetch ()) (pc + 1) 1 b1] μ :=
  serves_cons_ifetch (code_fetch h hw hk0 hv0).1 (code_fetch h hw hk0 hv0).2 <|
    serves_cons_ifetch (code_fetch h hw hk1 hv1).1 (code_fetch h hw hk1 hv1).2 rfl

/-- **`rep movsl`** (`f3 a5`): copy `4 * N` bytes. -/
theorem wp_movsl {E : CoPset} {Φ : Byte → IP} {f : Regs} {a pc : Addr} {bs : List Byte}
    {s d : Addr} {N : Nat} {dq : DFrac} {ps pd : Perm} {src dst : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = pc) (htx : TextPC pc)
    (hsi : (f .GPR)[Functions.RSI]! = s) (hdi : (f .GPR)[Functions.RDI]! = d)
    (hcx : ((f .GPR)[Functions.RCX]!).toNat = N)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = 0xf3#8)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = 0xa5#8)
    (hls : src.length = 4 * N) (hld : dst.length = 4 * N) (hps : ps.r = true)
    (hpr : pd.r = true) (hpw : pd.w = true) :
    ⊢ codeAt a bs -∗ bytesQ s dq ps src -∗ bytesAt d pd dst -∗
      ▷ (bytesQ s dq ps src -∗ bytesAt d pd src -∗ ∀ f', ⌜movsPost f f' pc s d 4 N⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hsi hdi hcx
  refine wp_movs 4 _ (by decide) hls hld hps hpr hpw
    (fun μ os h => not_atSyscall_of hrip (code_fetch h hw hk0 hv0).1 (by decide))
    (fun μ h => rm_pre h hw hk0 hv0 hk1 hv1)
    (fun v orc hc => (cycle_rep_movs_l f pc orc hcfg hrip htx v hc).mono ?_)
  rintro - f' - evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩

/-- **`rep movsb`** (`f3 a4`): copy `N` bytes. -/
theorem wp_movsb {E : CoPset} {Φ : Byte → IP} {f : Regs} {a pc : Addr} {bs : List Byte}
    {s d : Addr} {N : Nat} {dq : DFrac} {ps pd : Perm} {src dst : List Byte}
    (hcfg : Cfg f) (hrip : f .RIP = pc) (htx : TextPC pc)
    (hsi : (f .GPR)[Functions.RSI]! = s) (hdi : (f .GPR)[Functions.RDI]! = d)
    (hcx : ((f .GPR)[Functions.RCX]!).toNat = N)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) (hk0 : (pc - a).toNat + 1 ≤ bs.length)
    (hv0 : leBytes 1 (fun j => bs.getD ((pc - a).toNat + j) 0) = 0xf3#8)
    (hk1 : (pc + 1 - a).toNat + 1 ≤ bs.length)
    (hv1 : leBytes 1 (fun j => bs.getD ((pc + 1 - a).toNat + j) 0) = 0xa4#8)
    (hls : src.length = N) (hld : dst.length = N) (hps : ps.r = true)
    (hpr : pd.r = true) (hpw : pd.w = true) :
    ⊢ codeAt a bs -∗ bytesQ s dq ps src -∗ bytesAt d pd dst -∗
      ▷ (bytesQ s dq ps src -∗ bytesAt d pd src -∗ ∀ f', ⌜movsPost f f' pc s d 1 N⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hsi hdi hcx
  refine wp_movs 1 _ (by decide) (by omega) (by omega) hps hpr hpw
    (fun μ os h => not_atSyscall_of hrip (code_fetch h hw hk0 hv0).1 (by decide))
    (fun μ h => rm_pre h hw hk0 hv0 hk1 hv1)
    (fun v orc hc => (cycle_rep_movs_b f pc orc hcfg hrip htx v hc).mono ?_)
  rintro - f' - evs ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩, h10⟩

end SafeJIT.X86.Sep