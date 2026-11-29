/-
Weakest preconditions on the `safejit` image.

`Wp ok n s` says that every process state whose architectural state is `s` (in a
`Cfg` configuration, with `.text` loaded and only writable bytes stale in the
instruction cache) runs safely for `n` more steps, keeping its standard output in
`ok` (if it is in `ok` initially).
`wp_insn` executes the text instruction at `s.pc` with `Instr.next`, and
`wp_ecall` performs a syscall under the contract; together they turn proofs
about the binary into symbolic execution over `AState`.
-/
import SafeJIT.RV.ImageFacts
import SafeJIT.RV.Proc.Logic

namespace SafeJIT.Image
open SafeJIT.Proc

/-- If its standard output satisfies `ok`, every state with architectural state
`s` runs safely for `n` steps, keeping the standard output in `ok`. -/
def Wp (ok : List Byte → Prop) (n : Nat) (s : AState) : Prop :=
  ok (stdoutOf s.os.out) →
    ∀ σ, AState.of σ = s → Cfg σ.regs → textSegment.loaded σ.mem → DirtyW σ.mem → SafeN ok n σ

variable {ok : List Byte → Prop}

theorem Wp.mono {m n : Nat} {s : AState} (h : m ≤ n) (hw : Wp ok n s) : Wp ok m s :=
  fun ho σ hs hc ht hd => (hw ho σ hs hc ht hd).mono h

theorem textSegment_perm_w : textSegment.perm.w = false := rfl

/-- `.text` stays loaded across an instruction. -/
theorem loaded_sem (i : Instr) {r r' : Regs} {μ μ' : Mem} (ht : textSegment.loaded μ)
    (hp : i.Pre r μ) (h : i.Sem r μ r' μ') : textSegment.loaded μ' := by
  rcases i.sem_mem r μ r' μ' hp h with rfl | ⟨a, n, w, hw, rfl⟩
  · exact ht
  · exact Segment.loaded_store textSegment_perm_w ht w hw

/-- A permitted store keeps every dirty byte writable. -/
theorem dirtyW_store {μ : Mem} {a : Addr} {n : Nat} (w : BitVec (8 * n)) (hw : μ.writable a n)
    (hd : DirtyW μ) : DirtyW (μ.store a n w) := by
  intro x hx
  dsimp only [Mem.store] at hx ⊢
  by_cases hr : Mem.inRange a n x = true
  · rw [if_pos hr]
    obtain ⟨-, hall⟩ := hw
    have hi : (x - a).toNat < n := by simpa [Mem.inRange] using hr
    obtain ⟨c, hc, hcw⟩ := hall _ hi
    have e : a + BitVec.ofNat 64 (x - a).toNat = x := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    rw [e] at hc
    rw [hc]; exact ⟨_, rfl, hcw⟩
  · rw [if_neg hr]
    simp only [Bool.not_eq_true] at hr
    simp only [hr, Bool.false_or] at hx
    exact hd x hx

/-- Only writable bytes stay stale across an instruction. -/
theorem dirtyW_sem (i : Instr) {r r' : Regs} {μ μ' : Mem} (hd : DirtyW μ)
    (hp : i.Pre r μ) (h : i.Sem r μ r' μ') : DirtyW μ' := by
  rcases i.sem_mem r μ r' μ' hp h with rfl | ⟨a, n, w, hw, rfl⟩
  · exact hd
  · exact dirtyW_store w hw hd

theorem stepOK_insn {Inv : PState → Prop} {s : AState} (k : Nat) (hk : k < textLen)
    (hpc : s.pc = textAddr k) (i : Instr) (hi : textAt k = .insn i) (hpre : i.PreA s)
    (h : ∀ fl, ∀ σ', AState.of σ' = i.next s fl → σ'.os = s.os → Cfg σ'.regs →
      textSegment.loaded σ'.mem → DirtyW σ'.mem → Inv σ')
    (σ : PState) (hs : AState.of σ = s) (hc : Cfg σ.regs) (ht : textSegment.loaded σ.mem)
    (hd : DirtyW σ.mem) :
    StepOK Inv σ := by
  subst hs
  have hp := i.preA_of σ hpre
  refine stepOK_text σ hc ht hd k hk hpc i hi hp fun σ' hc' hos hsem => ?_
  obtain ⟨fl, hn⟩ := i.sem_next σ σ'.regs σ'.mem hsem
  refine h fl σ' ?_ hos hc' (loaded_sem i ht hp hsem) (dirtyW_sem i hd hp hsem)
  rw [hn, ← hos]; rfl

/-- **The instruction rule.** -/
theorem wp_insn {n : Nat} {s : AState} (k : Nat) (hk : k < textLen) (hpc : s.pc = textAddr k)
    (i : Instr) (hi : textAt k = .insn i) (hpre : i.PreA s) (h : ∀ fl, Wp ok n (i.next s fl)) :
    Wp ok n s := fun ho σ hs hc ht hd =>
  safeN_step (stepOK_insn k hk hpc i hi hpre (fun fl σ' h1 h0 h2 h3 h4 =>
    have ho' : OutOK ok σ' := by subst hs; rw [OutOK, h0]; exact ho
    ⟨ho', h fl (by rw [← h1]; exact ho') σ' h1 h2 h3 h4⟩) σ hs hc ht hd)

/-- **The instruction rule with a step index**, for back edges (Löb induction). -/
theorem wp_insn_later {n : Nat} {s : AState} (k : Nat) (hk : k < textLen)
    (hpc : s.pc = textAddr k) (i : Instr) (hi : textAt k = .insn i) (hpre : i.PreA s)
    (h : ∀ fl, Wp ok n (i.next s fl)) : Wp ok (n + 1) s := fun ho σ hs hc ht hd =>
  safeN_later (stepOK_insn k hk hpc i hi hpre (fun fl σ' h1 h0 h2 h3 h4 =>
    have ho' : OutOK ok σ' := by subst hs; rw [OutOK, h0]; exact ho
    ⟨ho', h fl (by rw [← h1]; exact ho') σ' h1 h2 h3 h4⟩) σ hs hc ht hd)

/-! ## Syscalls -/

/-- The syscall arguments `a0 .. a5` of an abstract state. -/
def sysArgA (s : AState) : Nat → BitVec 64
  | 0 => s.x 10 | 1 => s.x 11 | 2 => s.x 12 | 3 => s.x 13 | 4 => s.x 14 | 5 => s.x 15
  | _ => 0

/-- Six syscall arguments, then zeros. -/
def args6 (a0 a1 a2 a3 a4 a5 : BitVec 64) : Nat → BitVec 64
  | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
  | _ => 0

theorem sysArgA_eq (s : AState) :
    sysArgA s = args6 (s.x 10) (s.x 11) (s.x 12) (s.x 13) (s.x 14) (s.x 15) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

theorem sysArg_of (σ : PState) : sysArg σ.regs = sysArgA (AState.of σ) := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => rfl
  | _ + 6 => rfl

theorem cfg_syscall {f : Regs} (hc : Cfg f) (r v : BitVec 64) :
    Cfg ((f.set .x10 r).set .PC v) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hc
  cfg_post

theorem of_syscall (σ : PState) (r : BitVec 64) (μ : Mem) (os : OS) :
    AState.of { regs := (σ.regs.set .x10 r).set .PC (σ.regs .PC + 4), mem := μ, os := os } =
      ⟨(AState.of σ).pc + 4, updX (AState.of σ).x 10 r, (AState.of σ).f, μ, os⟩ := by
  simp only [AState.of]
  rw [AState.mk.injEq]
  refine ⟨rfl, funext fun j => ?_, funext fun j => ?_, rfl, rfl⟩
  · rw [show (σ.regs.set .x10 r).set .PC (σ.regs .PC + 4) =
        setGpr ((σ.regs.set .PC (σ.regs .PC + 4))) 10 r from ?_]
    · rw [gpr_setGpr _ _ _ _ (by decide), gpr_set_notGpr _ _ _ (by decide)]; rfl
    · funext q; cases q <;> rfl
  · rw [fpr_set_notFpr _ _ _ (by decide), fpr_set_notFpr _ _ _ (by decide)]

/-- **The syscall rule.** At an `ecall`, the contract must permit the syscall;
then every returning outcome must keep `.text` loaded and only writable bytes
stale in the instruction cache, keep the standard output in `ok`, and continue
safely after the `ecall`.  (Exiting is always safe.) -/
theorem wp_ecall {n : Nat} {s : AState} (k : Nat) (hk : k < textLen) (hpc : s.pc = textAddr k)
    (hi : textAt k = .ecall) (hok : ∃ o, sysStep (s.x 17) (sysArgA s) s.mem s.os o)
    (h : ∀ r μ os, sysStep (s.x 17) (sysArgA s) s.mem s.os (.ret r μ os) →
      textSegment.loaded μ ∧ DirtyW μ ∧ ok (stdoutOf os.out) ∧
        Wp ok n ⟨s.pc + 4, updX s.x 10 r, s.f, μ, os⟩) :
    Wp ok n s := by
  intro _ σ hs hc ht hd
  subst hs
  have hx17 : σ.regs .x17 = (AState.of σ).x 17 := rfl
  refine safeN_step (.inl ⟨atEcall_text σ ht hd k hk hpc hi, ?_, ?_⟩)
  · obtain ⟨o, ho⟩ := hok
    rw [← hx17, ← sysArg_of] at ho
    cases o with
    | exit c => exact ⟨_, _, ⟨_, ho, rfl, rfl⟩⟩
    | ret r μ os => exact ⟨_, _, ⟨_, ho, rfl, rfl⟩⟩
  · rintro e' σ' ⟨o, ho, ho'⟩ rfl
    cases o with
    | exit c => cases ho'.1
    | ret r μ os =>
      obtain ⟨-, rfl⟩ := ho'
      rw [hx17, sysArg_of] at ho
      obtain ⟨hl, hdw, ho', hw⟩ := h r μ os ho
      exact ⟨ho', hw ho' _ (of_syscall σ r μ os) (cfg_syscall hc _ _) hl hdw⟩

end SafeJIT.Image
