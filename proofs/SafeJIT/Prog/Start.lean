/-
Process start-up: from the kernel's exec state to `main`.

`binarySafe_of_wp` turns the adequacy theorem into a `Wp` obligation on the
initial architectural states.  `binarySafe_of_main` then executes `_start` and
the prologue of `__libc_start_main` symbolically, reducing `BinarySafe` to the
safety of `main` from the states described by `MainEntry`.
-/
import SafeJIT.Proc.MemFacts
import SafeJIT.Prog.Tactic

namespace SafeJIT.Image
open SafeJIT.Proc Mem

/-- **Adequacy for `Wp`**: it suffices that every initial architectural state
satisfies `Wp n` for every `n`. -/
theorem binarySafe_of_wp {P : List (List Byte) → Prop}
    (h : ∀ argv fs σ, P argv → Init entry segments argv fs σ → ∀ n, Wp n (AState.of σ)) :
    BinarySafeOn P :=
  safeOn_of_safeN fun argv fs σ hp hi n => by
    obtain ⟨sp, lo, hi', hr, hs, -, -, -, hcl, -⟩ := id hi
    exact h argv fs σ hp hi n σ rfl (execPost_of_initRegs hr).cfg
      (hs textSegment (by simp [segments])) fun x hx => by simp [hcl x] at hx

/-- A sub-range of a loaded segment is accessible with the segment's protection. -/
theorem Segment.loaded_can {s : Segment} {μ : Mem} (h : s.loaded μ) {p : Perm → Bool}
    (hp : p s.perm = true) (off n : Nat) (hn : off + n ≤ s.memsz)
    (hw : s.vaddr.toNat + s.memsz ≤ 2 ^ 64) : μ.can p (s.vaddr + BitVec.ofNat 64 off) n := by
  refine ⟨?_, fun i hi => ⟨⟨s.perm, s.data.getD (off + i) 0⟩, ?_, hp⟩⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [ofNat_add_ofNat]; exact h (off + i) (by omega)

/-- The bytes `[sp, sp + 8 * (argv.length + 2))` of the initial frame are read-write. -/
theorem StackFrame.can {μ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    (h : StackFrame μ sp lo hi argv) {p : Perm → Bool} (hp : p ⟨true, true, false⟩ = true)
    (n : Nat) (hn : n ≤ 8 * (argv.length + 2)) : μ.can p sp n := by
  obtain ⟨-, hhi, -, hlo, hsz, hrw, -⟩ := h
  have hhi' : hi.toNat ≤ 2 ^ 38 := hhi
  refine ⟨by omega, fun i hi => ?_⟩
  have ht : (sp + BitVec.ofNat 64 i).toNat = sp.toNat + i := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  obtain ⟨v, hv⟩ := hrw (sp + BitVec.ofNat 64 i) (by omega) (by omega)
  exact ⟨_, hv, hp⟩

theorem StackFrame.dataAddr {μ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    (h : StackFrame μ sp lo hi argv) : DataAddr sp 8 := by
  obtain ⟨hl, hhi, ha, hlo, hsz, -⟩ := h
  refine ⟨?_, .inr ⟨?_, ?_⟩⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_umod, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    show _ = 0; omega
  · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega

/-- `main`. -/
abbrev mainAddr : Addr := &main
/-- Where `main` returns to in `__libc_start_main` (`jal exit`). -/
abbrev mainRet : Addr := &__libc_start_main+0x10
/-- `__global_pointer$`. -/
abbrev gpAddr : Addr := &global_pointer
/-- `__libc_stack_top`: the end of `.bss`, top of the 64 MiB static stack. -/
abbrev stackTop : Addr := &__libc_stack_top

/-- The states in which `__libc_start_main` calls `main`.  `μ₀` is the memory
the kernel set up; since then `_start` has switched to the static stack and
`__libc_start_main` has saved its return address (`_start`'s `j .`) at
`stackTop - 8`.  `a0 = (int) argc`, `a1 = argv`. -/
structure MainEntry (P : List (List Byte) → Prop) (s : AState) : Prop where
  pc : s.pc = mainAddr
  x0 : s.x 0 = 0
  ra : s.x 1 = mainRet
  sp : s.x 2 = stackTop - 16
  gp : s.x 3 = gpAddr
  fp : s.x 8 = 0
  init : ∃ argv fs μ₀ sp₀ lo hi, P argv ∧
    (∀ seg ∈ segments, seg.loaded μ₀) ∧
    StackFrame μ₀ sp₀ lo hi argv ∧ lo.toNat + minStack ≤ sp₀.toNat ∧
    μ₀.Sane ∧ (∀ a, μ₀.dirty a = false) ∧ (∀ a ∈ argv, 0 ∉ a) ∧ s.os = initOS fs ∧
    s.x 10 = BitVec.signExtend 64 ((BitVec.ofNat 64 argv.length).extractLsb' 0 32) ∧
    s.x 11 = sp₀ + 8 ∧
    s.mem = μ₀.store (stackTop - 8) 8 &_start+0x24

/-- **Start-up**: `BinarySafeOn P` follows from the safety of `main` on every
`MainEntry P` state. -/
theorem binarySafe_of_main {P : List (List Byte) → Prop} (h : ∀ n s, MainEntry P s → Wp n s) :
    BinarySafeOn P := by
  refine binarySafe_of_wp fun argv fs σ hp hi n => ?_
  obtain ⟨sp₀, lo, hi', hr, hs, hf, hmin, hsane, hcl, hz, hos⟩ := hi
  have hep := execPost_of_initRegs hr
  generalize hAS : AState.of σ = s
  obtain ⟨pc, x, f, μ, os⟩ := s
  have hpc : pc = entry := by
    have := congrArg AState.pc hAS; simp only [AState.of] at this; rw [← this, hep.pc]
  have hx0 : x 0 = 0 := by
    have := congrArg AState.x hAS; simp only [AState.of] at this; rw [← this]; rfl
  have hx2 : x 2 = sp₀ := by
    have := congrArg AState.x hAS; simp only [AState.of] at this; rw [← this]; exact hep.sp
  have hμ : μ = σ.mem := by
    have := congrArg AState.mem hAS; simp only [AState.of] at this; exact this.symm
  have hos' : os = σ.os := by
    have := congrArg AState.os hAS; simp only [AState.of] at this; exact this.symm
  subst hpc hμ hos'
  have hl := hf.2.2.2.2.2.2.1
  have hd := hs dataSegment (by simp [segments])
  unfold entry
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step; wp_step; wp_step; wp_step
  all_goals rw [hx2] at *
  · rw [hl]
    refine h n _ ⟨rfl, by simp [hx0], rfl, rfl, rfl, rfl, ?_⟩
    exact ⟨argv, fs, σ.mem, sp₀, lo, hi', hp, hs, hf, hmin, hsane, hcl, hz, hos, rfl, rfl, rfl⟩
  · show DataAddr (dataSegment.vaddr + BitVec.ofNat 64 (&__libc_stack_top - 8 - &__DATA_BEGIN__)) 8 ∧
      σ.mem.readable (dataSegment.vaddr + BitVec.ofNat 64 (&__libc_stack_top - 8 - &__DATA_BEGIN__)) 8 ∧
      σ.mem.writable (dataSegment.vaddr + BitVec.ofNat 64 (&__libc_stack_top - 8 - &__DATA_BEGIN__)) 8
    exact ⟨by unfold DataAddr; decide, Segment.loaded_can hd (p := Perm.r) rfl _ 8 (by decide) (by decide),
      Segment.loaded_can hd (p := Perm.w) rfl _ 8 (by decide) (by decide)⟩
  · exact ⟨StackFrame.dataAddr hf, ⟨_, hl⟩, StackFrame.can hf (p := Perm.r) rfl 8 (by omega)⟩

end SafeJIT.Image
