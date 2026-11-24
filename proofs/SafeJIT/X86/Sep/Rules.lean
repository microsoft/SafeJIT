/-
Separation-logic rules for x86 cycles (instructions).

An instruction's footprint is a list of byte ranges (`Chunk`s, owned with any
fraction: the code, data it reads), plus at most one fully owned range it
writes.  The rules reduce the WP of a cycle to a pure obligation (`StepS`)
about *every* memory holding the footprint: RIP is not at a `syscall`, every
execution of the cycle succeeds, and (`wp_cycle_w`) it writes only inside the
owned range, leaving the bytes `bs'` there.  `xstep` (`Sep/StepTac`)
discharges these obligations with the bridge lemmas.
-/
import SafeJIT.X86.Sep.Res
import SafeJIT.X86.Code
import Iris.ProgramLogic.Lifting

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Byte Mem OS Cell Perm SysOutcome)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Pure facts -/

/-- `bs` lies at `a` in `μ` with protection `p`. -/
def Holds (μ : Mem) (a : Addr) (p : Perm) (bs : List Byte) : Prop :=
  ∀ i < bs.length, μ (a + BitVec.ofNat 64 i) = some ⟨p, bs.getD i 0⟩

/-- `μ'` agrees with `μ` outside `[a, a+n)`. -/
def Writes (a : Addr) (n : Nat) (μ μ' : Mem) : Prop :=
  ∀ x, (∀ i < n, x ≠ a + BitVec.ofNat 64 i) → μ' x = μ x

/-- A byte range of a footprint. -/
structure Chunk where
  a : Addr
  dq : DFrac
  p : Perm
  bs : List Byte

def Chunk.Holds (μ : Mem) (k : Chunk) : Prop :=
  Sep.Holds μ k.a k.p k.bs ∧ k.a.toNat + k.bs.length < 2 ^ 64 ∧
    ∀ i < k.bs.length, UserAddr (k.a + BitVec.ofNat 64 i)

/-- The pure obligation of a cycle from registers `f` in memory `μ`. -/
def StepS (f : Regs) (μ : Mem) (os : OS) (Q : Regs → Mem → Prop) : Prop :=
  ¬ atSyscall ⟨f, μ, os⟩ ∧ wpS ⟨f, μ, os⟩ cycle (fun _ σ' => σ'.os = os ∧ Q σ'.regs σ'.mem)

theorem Runs.exists {X : Type} (m : SailM X) :
    ∀ (σ : PState) (Q : X → PState → Prop), Runs σ m Q →
      ∃ x σ', Q x σ' ∧ Runs σ m (fun x' σ'' => x' = x ∧ σ'' = σ') := by
  induction m with
  | pure x => intro σ Q h; exact ⟨x, σ, h, rfl, rfl⟩
  | impure call k ih =>
    intro σ Q h
    cases call with
    | error e => exact h.elim
    | ok o =>
      obtain ⟨v, σ', hs, hr⟩ := h
      obtain ⟨x, σ'', hq, hr'⟩ := ih v σ' Q hr
      exact ⟨x, σ'', hq, v, σ', hs, hr'⟩

/-- A cycle obligation gives a step, and every step satisfies it. -/
theorem StepS.astep {f : Regs} {m : AMem} {Q : Regs → Mem → Prop} (h : StepS f m.mem m.os Q) :
    (∃ e' m', AStep (.run f) m e' m') ∧
    ∀ e' m', AStep (.run f) m e' m' → ∃ f', e' = .run f' ∧ m'.os = m.os ∧ Q f' m'.mem := by
  obtain ⟨hns, hw⟩ := h
  have hw' : wpS (st f m) cycle (fun _ _ => True) := wpS_mono _ _ _ _ (fun _ _ _ => trivial) hw
  refine ⟨?_, ?_⟩
  · obtain ⟨_, σ', -, hr⟩ := Runs.exists _ _ _ (wpS_runs _ _ _ hw)
    exact ⟨_, _, AStep.cycle σ'.regs ⟨σ'.mem, σ'.os⟩ hns hw' (Runs.mono _ _ _ _ (fun _ _ h => h.2) hr)⟩
  · intro e' m' hs
    cases hs with
    | cycle f' m' _ _ hr =>
      obtain ⟨_, σ', ⟨⟨hos, hq⟩, rfl⟩, -⟩ := Runs.exists _ _ _ (wpS_runs_and _ _ _ _ hw hr)
      exact ⟨f', rfl, hos, hq⟩
    | sysRet _ _ _ _ _ ha => exact absurd ha hns
    | sysExit _ ha => exact absurd ha hns

theorem add_one_ofNat (a : Addr) (i : Nat) :
    a + 1 + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (i + 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega

theorem ofNat_ne_zero {i : Nat} (h0 : 0 < i) (h : i < 2 ^ 64) :
    BitVec.ofNat 64 i ≠ 0 := by
  intro he
  have := congrArg BitVec.toNat he
  simp at this; omega

variable [G : EngineGS]

/-! ## Ghost lookup and update of byte ranges -/

theorem bytesQ_lookup {h : MemF Cell} {dq : DFrac} {p : Perm} :
    ∀ (bs : List Byte) (a : Addr),
    ⊢ (G.γm ↪●MAP h) -∗ bytesQ a dq p bs -∗
      ⌜∀ i < bs.length, get? h (a + BitVec.ofNat 64 i) = some ⟨p, bs.getD i 0⟩⌝
  | [], a => by
    iintro _ _; ipureintro; intro i hi; simp at hi
  | b :: bs, a => by
    simp only [bytesQ, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    ihave %h0 := ghost_map_lookup $$ Hauth H0
    ihave %h1 := bytesQ_lookup bs (a + 1) $$ Hauth Hrest
    ipureintro
    intro i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h1 i (by simp at hi; omega)
      rw [add_one_ofNat] at this
      simpa using this

omit G in
/-- An owned range does not wrap around the address space. -/
theorem fits_of_user {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hok : MemOK h μ)
    (hh : ∀ i < bs.length, get? h (a + BitVec.ofNat 64 i) = some ⟨p, bs.getD i 0⟩) :
    a.toNat + bs.length < 2 ^ 64 := by
  refine Nat.lt_of_not_le fun hl => ?_
  have ht : (BitVec.allOnes 64 - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_allOnes]; have := a.isLt; omega
  have hi : (BitVec.allOnes 64 - a).toNat < bs.length := by have := a.isLt; omega
  have hu := hok.user _ _ (hh _ hi)
  simp only [UserAddr, SafeJIT.Proc.Sys.userTop, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hu
  have : (a + (BitVec.allOnes 64 - a)) = BitVec.allOnes 64 := by bv_omega
  rw [this] at hu
  simp at hu

theorem bytesQ_update {p : Perm} :
    ∀ (bs bs' : List Byte) (a : Addr) (h : MemF Cell), bs'.length = bs.length →
    bs.length < 2 ^ 64 →
    ⊢ (G.γm ↪●MAP h) -∗ bytesAt a p bs ==∗ ∃ h' : MemF Cell, (G.γm ↪●MAP h') ∗
      bytesAt a p bs' ∗
      ⌜(∀ i < bs.length, get? h' (a + BitVec.ofNat 64 i) = some ⟨p, bs'.getD i 0⟩) ∧
        ∀ x, (∀ i < bs.length, x ≠ a + BitVec.ofNat 64 i) → get? h' x = get? h x⌝
  | [], [], a, h, _, _ => by
    iintro Hauth _
    imodintro
    iexists h
    iframe Hauth
    isplitl []
    · simp only [bytesQ]; iempintro
    · ipureintro; exact ⟨fun i hi => by simp at hi, fun _ _ => rfl⟩
  | b :: bs, b' :: bs', a, h, hlen, hn => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen hn
    simp only [bytesQ, ptsC]
    iintro Hauth ⟨H0, Hrest⟩
    imod (ghost_map_update (H := MemF) ⟨p, b'⟩) $$ Hauth H0 with ⟨Hauth, H0⟩
    imod (bytesQ_update bs bs' (a + 1) _ hlen (by omega)) $$ Hauth Hrest with ⟨%h', Hauth, Hrest, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth H0 Hrest
    ipureintro
    have hne : ∀ i < bs.length, a ≠ a + 1 + BitVec.ofNat 64 i := by
      intro i hi he
      rw [add_one_ofNat] at he
      have := ofNat_ne_zero (i := i + 1) (by omega) (by omega)
      apply this
      have := congrArg (· - a) he
      simp only [BitVec.sub_self] at this
      rw [BitVec.add_comm, BitVec.add_sub_cancel] at this
      exact this.symm
    refine ⟨fun i hi => ?_, fun x hx => ?_⟩
    · cases i with
      | zero =>
        simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, List.getD_cons_zero]
        rw [hh'.2 a (hne)]
        simp [LawfulPartialMap.get?_insert]
      | succ i =>
        have := hh'.1 i (by simp at hi; omega)
        rw [add_one_ofNat] at this
        simpa using this
    · rw [hh'.2 x fun i hi he => hx (i + 1) (by simp; omega) (by rw [he, add_one_ofNat])]
      have : a ≠ x := fun he => hx 0 (by simp) (by simp [he])
      simp [LawfulPartialMap.get?_insert, this]

/-- The footprint resources. -/
def chunks : List Chunk → IP
  | [] => iprop(emp)
  | k :: ks => iprop(bytesQ k.a k.dq k.p k.bs ∗ chunks ks)

theorem chunks_lookup {h : MemF Cell} {μ : Mem} (hok : MemOK h μ) :
    ∀ ks : List Chunk, ⊢ (G.γm ↪●MAP h) -∗ chunks ks -∗ ⌜∀ k ∈ ks, k.Holds μ⌝
  | [] => by iintro _ _; ipureintro; intro k hk; simp at hk
  | k :: ks => by
    simp only [chunks]
    iintro Hauth ⟨H0, Hrest⟩
    ihave %h0 := bytesQ_lookup k.bs k.a $$ Hauth H0
    ihave %h1 := chunks_lookup hok ks $$ Hauth Hrest
    ipureintro
    intro k' hk'
    rcases List.mem_cons.1 hk' with rfl | hk'
    · exact ⟨fun i hi => hok.sub _ _ (h0 i hi), fits_of_user hok h0, fun i hi => hok.user _ _ (h0 i hi)⟩
    · exact h1 k' hk'

/-! ## Lifting -/

theorem wp_run {E : CoPset} {f : Regs} {Φ : Byte → IP} :
    (∀ m, memInterp m ={E,∅}=∗ ⌜∃ e' m', AStep (.run f) m e' m'⌝ ∗
      ▷ ∀ e' m', ⌜AStep (.run f) m e' m'⌝ ={∅,E}=∗ memInterp m' ∗ WP e' @ Stuckness.NotStuck; E {{ Φ }})
    ⊢ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H
  iapply wp_lift_step rfl
  iintro %σ %ns %obs %obs' %nt Hσ
  imod H $$ %σ Hσ with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e', m', hs⟩ := hred
    exact ⟨[], e', m', [], rfl, rfl, hs⟩
  iintro !> %e₂ %σ₂ %eₜ %hstep _
  obtain ⟨-, rfl, hs⟩ := hstep
  imod H $$ %e₂ %σ₂ %hs with ⟨Hσ, Hwp⟩
  imodintro
  iframe Hσ Hwp
  exact BigSepL.bigSepL_nil_intro

/-! ## Cycle rules -/

/-- **A cycle that writes no memory.** -/
theorem wp_cycle {E : CoPset} {f : Regs} (ks : List Chunk) {Post : Regs → Prop} {Φ : Byte → IP}
    (hS : ∀ μ os, (∀ k ∈ ks, k.Holds μ) → StepS f μ os fun f' μ' => μ' = μ ∧ Post f') :
    ⊢ chunks ks -∗ ▷ (chunks ks -∗ ∀ f', ⌜Post f'⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hk H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos⟩
  ihave %hks := chunks_lookup hok ks $$ Hauth Hk
  obtain ⟨hred, hall⟩ := (hS m.mem m.os hks).astep (m := m)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact hred
  iintro !> %e' %m' %hs
  obtain ⟨f', rfl, hos, hmem, hp⟩ := hall e' m' hs
  have hm : m' = m := by cases m; cases m'; simp_all
  subst hm
  imod Hclose with -
  imodintro
  isplitl [Hauth Hos]
  · iexists h
    iframe Hauth Hos
    ipureintro; exact hok
  · iapply H $$ Hk %f' %hp

/-- **A cycle that writes inside the owned range `bs` at `a`**, leaving `bs'`
there. -/
theorem wp_cycle_w {E : CoPset} {f : Regs} (ks : List Chunk) (a : Addr) (p : Perm)
    (bs bs' : List Byte) {Post : Regs → Prop} {Φ : Byte → IP} (hlen : bs'.length = bs.length)
    (hS : ∀ μ os, (∀ k ∈ ks, k.Holds μ) → Holds μ a p bs → a.toNat + bs.length < 2 ^ 64 →
      (∀ i < bs.length, UserAddr (a + BitVec.ofNat 64 i)) → StepS f μ os fun f' μ' =>
      Writes a bs.length μ μ' ∧ Holds μ' a p bs' ∧ Post f') :
    ⊢ chunks ks -∗ bytesAt a p bs -∗ ▷ (chunks ks -∗ bytesAt a p bs' -∗ ∀ f', ⌜Post f'⌝ -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hk Hb H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos⟩
  ihave %hks := chunks_lookup hok ks $$ Hauth Hk
  ihave %hb := bytesQ_lookup bs a $$ Hauth Hb
  have hfit := fits_of_user hok hb
  obtain ⟨hred, hall⟩ := (hS m.mem m.os hks (fun i hi => hok.sub _ _ (hb i hi)) hfit
    (fun i hi => hok.user _ _ (hb i hi))).astep (m := m)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact hred
  iintro !> %e' %m' %hs
  obtain ⟨f', rfl, hos, hw, hh', hp⟩ := hall e' m' hs
  imod (bytesQ_update bs bs' a h hlen (by omega)) $$ Hauth Hb with ⟨%h', Hauth, Hb, %hu⟩
  imod Hclose with -
  imodintro
  isplitl [Hauth Hos]
  · iexists h'
    rw [hos]
    iframe Hauth Hos
    ipureintro
    constructor
    · intro x c hx
      by_cases hin : ∃ i < bs.length, x = a + BitVec.ofNat 64 i
      · obtain ⟨i, hi, rfl⟩ := hin
        rw [hu.1 i hi] at hx
        rw [hh' i (hlen ▸ hi)]
        exact hx
      · have hout : ∀ i < bs.length, x ≠ a + BitVec.ofNat 64 i := fun i hi he => hin ⟨i, hi, he⟩
        rw [hu.2 x hout] at hx
        rw [hw x hout]
        exact hok.sub _ _ hx
    · intro x c hx
      by_cases hin : ∃ i < bs.length, x = a + BitVec.ofNat 64 i
      · obtain ⟨i, hi, rfl⟩ := hin
        exact hok.user _ _ (hb i hi)
      · have hout : ∀ i < bs.length, x ≠ a + BitVec.ofNat 64 i := fun i hi he => hin ⟨i, hi, he⟩
        rw [hu.2 x hout] at hx
        exact hok.user _ _ hx
  · iapply H $$ Hk Hb %f' %hp

/-! ## Syscalls -/

/-- **A `syscall` that exits with code `c`.** -/
theorem wp_syscall_exit {E : CoPset} {f : Regs} (ks : List Chunk) {c : Byte} {Φ : Byte → IP}
    (hS : ∀ μ os, (∀ k ∈ ks, k.Holds μ) → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hx : ∀ μ os o, sysStep (f.gpr 0) (sysArg f) μ os o ↔ o = .exit c) :
    ⊢ chunks ks -∗ Φ c -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hk HΦ
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos⟩
  ihave %hks := chunks_lookup hok ks $$ Hauth Hk
  have ha := hS m.mem m.os hks
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact ⟨_, _, AStep.sysExit c ha htf ((hx _ _ _).2 rfl)⟩
  iintro !> %e' %m' %hs
  cases hs with
  | cycle _ _ hns _ _ => exact (hns ha).elim
  | sysRet _ _ _ _ _ _ _ ho => cases (hx _ _ _).1 ho
  | sysExit c' _ _ ho =>
    cases (hx _ _ _).1 ho
    imod Hclose with -
    imodintro
    isplitl [Hauth Hos]
    · iexists h
      iframe Hauth Hos
      ipureintro; exact hok
    · iapply wp_value' (Expr := AExpr) $$ HΦ

/-- **A `syscall` that returns.**  The caller updates the ghost state for each
possible kernel outcome; RCX and R11 are clobbered arbitrarily. -/
theorem wp_syscall_ret {E : CoPset} {f : Regs} (ks : List Chunk) {Φ : Byte → IP}
    (hS : ∀ μ os, (∀ k ∈ ks, k.Holds μ) → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnx : ∀ μ os c, ¬ sysStep (f.gpr 0) (sysArg f) μ os (.exit c)) :
    ⊢ chunks ks -∗
      (∀ h μ os, (G.γm ↪●MAP h) -∗ ⌜MemOK h μ⌝ -∗ (G.γo ↪VAR{.own (1 : Qp).half} os) ==∗
        ⌜∃ o, sysStep (f.gpr 0) (sysArg f) μ os o⌝ ∗
        ∀ r μ' os', ⌜sysStep (f.gpr 0) (sysArg f) μ os (.ret r μ' os')⌝ ==∗
          ∃ h', (G.γm ↪●MAP h') ∗ ⌜MemOK h' μ'⌝ ∗ (G.γo ↪VAR{.own (1 : Qp).half} os') ∗
            ∀ rcx r11, WP (AExpr.run ((f.set .GPR (sysRetGprs f r rcx r11)).set .RIP (f .RIP + 2)))
              @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hk H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos⟩
  ihave %hks := chunks_lookup hok ks $$ Hauth Hk
  have ha := hS m.mem m.os hks
  imod H $$ %h %m.mem %m.os Hauth %hok Hos with ⟨%hprog, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    obtain ⟨o, ho⟩ := hprog
    cases o with
    | exit c => exact absurd ho (hnx _ _ c)
    | ret v μ os => exact ⟨_, _, AStep.sysRet v 0 0 μ os ha htf ho⟩
  iintro !> %e' %m' %hs
  cases hs with
  | cycle _ _ hns _ _ => exact (hns ha).elim
  | sysExit c _ _ ho => exact absurd ho (hnx _ _ c)
  | sysRet v rcx r11 μ' os' _ _ ho =>
    imod H $$ %v %μ' %os' %ho with ⟨%h', Hauth, %hok', Hos, Hwp⟩
    imod Hclose with -
    imodintro
    isplitl [Hauth Hos]
    · iexists h'
      iframe Hauth Hos
      ipureintro; exact hok'
    · iapply Hwp

/-! ## Code-relative rules

Code is owned read-only (`codeAt`, persistent); `Holds` of the code is
`(codeSeg a bs).loaded`, which the `x86_step` machinery consumes. -/

/-- The read-execute code bytes `bs` at `a`, owned read-only. -/
abbrev codeAt (a : Addr) (bs : List Byte) : IP := bytesQ a .discard ⟨true, false, true⟩ bs

omit G in
theorem code_chunk {μ : Mem} {a : Addr} {bs : List Byte}
    (h : ∀ k ∈ [(⟨a, .discard, ⟨true, false, true⟩, bs⟩ : Chunk)], k.Holds μ) :
    (codeSeg a bs).loaded μ := (h _ (List.mem_singleton_self _)).1

/-- **A step that accesses no data** (or only the code). -/
theorem wp_step {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Post : Regs → Prop}
    {Φ : Byte → IP}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → StepS f μ os fun f' μ' => μ' = μ ∧ Post f') :
    ⊢ codeAt a bs -∗ ▷ (∀ f', ⌜Post f'⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_cycle [⟨a, .discard, ⟨true, false, true⟩, bs⟩]
    fun μ os hk => hS μ os (code_chunk hk)) $$ [Hc]
  · simp only [chunks]; isplitl []
    · iexact Hc
    · iempintro
  iintro !> - %f' %hp
  iapply H $$ %f' %hp

/-- **A step that reads the bytes `ds` at `d`** (owned with any fraction). -/
theorem wp_step_r {E : CoPset} {f : Regs} {a d : Addr} {bs ds : List Byte} {dq : DFrac} {p : Perm}
    {Post : Regs → Prop} {Φ : Byte → IP}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → Holds μ d p ds → d.toNat + ds.length < 2 ^ 64 →
      (∀ i < ds.length, UserAddr (d + BitVec.ofNat 64 i)) →
      StepS f μ os fun f' μ' => μ' = μ ∧ Post f') :
    ⊢ codeAt a bs -∗ bytesQ d dq p ds -∗
      ▷ (bytesQ d dq p ds -∗ ∀ f', ⌜Post f'⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd H
  iapply (wp_cycle [⟨a, .discard, ⟨true, false, true⟩, bs⟩, ⟨d, dq, p, ds⟩]
    fun μ os hk => hS μ os (hk _ (.head _)).1 (hk _ (.tail _ (.head _))).1 (hk _ (.tail _ (.head _))).2.1
      (hk _ (.tail _ (.head _))).2.2) $$ [Hc Hd]
  · simp only [chunks]; isplitl [Hc]
    · iexact Hc
    · isplitl [Hd]
      · iexact Hd
      · iempintro
  simp only [chunks]
  iintro !> ⟨-, Hd, -⟩ %f' %hp
  iapply H $$ Hd %f' %hp

/-- **A step that writes inside the owned bytes `ds` at `d`**, leaving `ds'`. -/
theorem wp_step_w {E : CoPset} {f : Regs} {a d : Addr} {bs : List Byte} (ds ds' : List Byte)
    {p : Perm} {Post : Regs → Prop} {Φ : Byte → IP} (hlen : ds'.length = ds.length)
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → Holds μ d p ds → d.toNat + ds.length < 2 ^ 64 →
      (∀ i < ds.length, UserAddr (d + BitVec.ofNat 64 i)) →
      StepS f μ os fun f' μ' => Writes d ds.length μ μ' ∧ Holds μ' d p ds' ∧ Post f') :
    ⊢ codeAt a bs -∗ bytesAt d p ds -∗
      ▷ (bytesAt d p ds' -∗ ∀ f', ⌜Post f'⌝ -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hd H
  iapply (wp_cycle_w [⟨a, .discard, ⟨true, false, true⟩, bs⟩] d p ds ds' hlen
    fun μ os hk => hS μ os (code_chunk hk)) $$ [Hc] Hd
  · simp only [chunks]; isplitl []
    · iexact Hc
    · iempintro
  iintro !> - Hd %f' %hp
  iapply H $$ Hd %f' %hp

/-- **`exit_group`** at a `syscall` in the code. -/
theorem wp_exit {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {c : Byte} {Φ : Byte → IP}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hx : ∀ μ os o, sysStep (f.gpr 0) (sysArg f) μ os o ↔ o = .exit c) :
    ⊢ codeAt a bs -∗ Φ c -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HΦ
  iapply (wp_syscall_exit [⟨a, .discard, ⟨true, false, true⟩, bs⟩]
    (fun μ os hk => hS μ os (code_chunk hk)) htf hx) $$ [Hc] HΦ
  simp only [chunks]; isplitl []
  · iexact Hc
  · iempintro

/-! ## Accessing owned bytes -/


omit G in
theorem Holds.load {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    (hw : a.toNat + bs.length < 2 ^ 64) {n off : Nat} (hn : off + n ≤ bs.length) :
    μ.load (a + BitVec.ofNat 64 off) n = some (leBytes n fun j => bs.getD (off + j) 0) :=
  Segment.load (s := ⟨a, bs.length, bs, p⟩) h (by simp only; omega) hn

omit G in
theorem Holds.can {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    (hw : a.toNat + bs.length < 2 ^ 64) {q : Perm → Bool} (hq : q p = true) {n off : Nat}
    (hn : off + n ≤ bs.length) : μ.can q (a + BitVec.ofNat 64 off) n :=
  Segment.can (s := ⟨a, bs.length, bs, p⟩) h (by simp only; omega) hq hn

omit G in
theorem Holds.readable {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    (hw : a.toNat + bs.length < 2 ^ 64) (hq : p.r = true) {n off : Nat}
    (hn : off + n ≤ bs.length) : μ.readable (a + BitVec.ofNat 64 off) n :=
  h.can hw hq hn

omit G in
theorem Holds.writable {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    (hw : a.toNat + bs.length < 2 ^ 64) (hq : p.w = true) {n off : Nat}
    (hn : off + n ≤ bs.length) : μ.writable (a + BitVec.ofNat 64 off) n :=
  h.can hw hq hn

omit G in
theorem Holds.load1 {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    {i : Nat} (hi : i < bs.length) : μ.load (a + BitVec.ofNat 64 i) 1 = some (bs.getD i 0) := by
  simp [Mem.load, h i hi]; bv_decide

omit G in
theorem ofNat_sub_ofNat_ne {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : j ≠ i) (a : Addr) :
    ¬ (a + BitVec.ofNat 64 j - (a + BitVec.ofNat 64 i)).toNat < 1 := by
  intro hl
  apply h
  have h3 : BitVec.ofNat 64 j = BitVec.ofNat 64 i := by
    generalize BitVec.ofNat 64 j = x at *
    generalize BitVec.ofNat 64 i = y at *
    bv_omega
  have := congrArg BitVec.toNat h3
  simp [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this
  exact this

omit G in
theorem writes_store1 {μ : Mem} {a : Addr} {n i : Nat} (hi : i < n) (w : BitVec (8 * 1)) :
    Writes a n μ (μ.store (a + BitVec.ofNat 64 i) 1 w) := by
  intro x hx
  rw [Mem.store_apply, if_neg]
  simp only [Mem.inRange, decide_eq_true_eq]
  intro hl
  apply hx i hi
  generalize a + BitVec.ofNat 64 i = y at *
  bv_omega

omit G in
theorem Holds.store1 {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte} (h : Holds μ a p bs)
    (hw : bs.length < 2 ^ 64) {i : Nat} (hi : i < bs.length) (w : BitVec (8 * 1)) :
    Holds (μ.store (a + BitVec.ofNat 64 i) 1 w) a p (bs.set i w) := by
  intro j hj
  rw [List.length_set] at hj
  rw [Mem.store_apply]
  by_cases e : j = i
  · subst e
    simp [Mem.inRange, h j hj, List.getD_eq_getElem?_getD, hj]
  · rw [if_neg (by simpa [Mem.inRange] using ofNat_sub_ofNat_ne (by omega) (by omega) e a), h j hj]
    simp [List.getD_eq_getElem?_getD, Ne.symm e]

/-- The little-endian bytes of a 64-bit word. -/
def qword (w : BitVec 64) : List Byte := (List.range 8).map fun j => w.extractLsb' (8 * j) 8

omit G in
theorem leBytes_qword (w : BitVec 64) : leBytes 8 (fun j => (qword w).getD j 0) = w := by
  simp [qword, leBytes, List.range_succ]
  bv_decide

omit G in
/-- A word held at `a` loads. -/
theorem Holds.load8 {μ : Mem} {a : Addr} {p : Perm} {w : BitVec 64} (h : Holds μ a p (qword w))
    (hw : a.toNat + (qword w).length < 2 ^ 64) : μ.load a 8 = some w := by
  have := h.load hw (n := 8) (off := 0) (by simp [qword])
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.zero_add] at this
  exact this.trans (congrArg some (leBytes_qword w))

end SafeJIT.X86.Sep
