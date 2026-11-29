/-
Process start-up: from the kernel's exec state to `main`.

`binarySafe_of_wp` turns the adequacy theorem into a `Wp` obligation on the
initial architectural states.  `binarySafe_of_main` then executes `_start`,
`__libc_start` (which exits unless the initial frame and the argument strings
lie below `Sys.userTop`) and the prologue of `__libc_start_main` symbolically,
reducing `BinarySafe` to the safety of `main` from the states described by
`MainEntry`.
-/
import SafeJIT.Proc.MemFacts
import SafeJIT.RV.Prog.Spec

namespace SafeJIT.Image

variable {ok : List Proc.Byte → Prop}
open SafeJIT.Proc Mem

/-- **Adequacy for `Wp`**: it suffices that every initial architectural state
satisfies `Wp ok n` for every `n`; then the output also stays in `ok` (if the
empty output is in `ok`). -/
theorem binaryOut_of_wp {P : List (List Byte) → Prop} (h0 : ok [])
    (h : ∀ argv fs σ, P argv → Init entry segments argv fs σ → ∀ n, Wp ok n (AState.of σ)) :
    BinarySafeOn P ∧ OutputOn P ok entry segments := by
  have hs : ∀ argv fs σ, P argv → Init entry segments argv fs σ → ∀ n, SafeN ok n σ :=
    fun argv fs σ hp hi n => by
      obtain ⟨sp, lo, hi', hr, hs, -, -, hcl, -, hos⟩ := id hi
      refine h argv fs σ hp hi n ?_ σ rfl (execPost_of_initRegs hr).cfg
        (hs textSegment (by simp [segments])) fun x hx => by simp [hcl x] at hx
      show ok (stdoutOf σ.os.out); rw [hos]; exact h0
  exact ⟨safeOn_of_safeN hs, outputOn_of_safeN h0 hs⟩

/-- A sub-range of a loaded segment is accessible with the segment's protection. -/
theorem Segment.loaded_can {s : Segment} {μ : Mem} (h : s.loaded μ) {p : Perm → Bool}
    (hp : p s.perm = true) (off n : Nat) (hn : off + n ≤ s.memsz)
    (hw : s.vaddr.toNat + s.memsz ≤ 2 ^ 64) : μ.can p (s.vaddr + BitVec.ofNat 64 off) n := by
  refine ⟨?_, fun i hi => ⟨⟨s.perm, s.data.getD (off + i) 0⟩, ?_, hp⟩⟩
  · simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  · rw [ofNat_add_ofNat]; exact h (off + i) (by omega)

/-- `main`. -/
abbrev mainAddr : Addr := &main
/-- Where `main` returns to in `__libc_start_main` (`jal exit`). -/
abbrev mainRet : Addr := &__libc_start_main+0x10
/-- `__global_pointer$`. -/
abbrev gpAddr : Addr := &global_pointer
/-- `__libc_stack_top`: the end of `.bss`, top of the 64 MiB static stack. -/
abbrev stackTop : Addr := &__libc_stack_top

/-- The states in which `__libc_start_main` calls `main`.  `μ₀` is the memory
the kernel set up; since then `_start` has switched to the static stack,
`__libc_start` has checked that the initial frame and the argument strings lie
below `Sys.userTop`, and it and `__libc_start_main` have saved their return
addresses at `stackTop - 8` and `stackTop - 24`.  `a0 = (int) argc`,
`a1 = argv`.  `hi` is the kernel's stack end clamped to `Sys.userTop`. -/
structure MainEntry (P : List (List Byte) → Prop) (s : AState) : Prop where
  pc : s.pc = mainAddr
  x0 : s.x 0 = 0
  ra : s.x 1 = mainRet
  sp : s.x 2 = stackTop - 32
  gp : s.x 3 = gpAddr
  fp : s.x 8 = 0
  init : ∃ argv fs μ₀ sp₀ lo hi, P argv ∧
    (∀ seg ∈ segments, seg.loaded μ₀) ∧
    StackFrame μ₀ sp₀ lo hi argv ∧ hi.toNat ≤ Sys.userTop ∧
    μ₀.Sane ∧ (∀ a, μ₀.dirty a = false) ∧ (∀ a ∈ argv, 0 ∉ a) ∧ s.os = initOS fs ∧
    s.x 10 = BitVec.signExtend 64 ((BitVec.ofNat 64 argv.length).extractLsb' 0 32) ∧
    s.x 11 = sp₀ + 8 ∧
    s.mem = (μ₀.store (stackTop - 8) 8 &_start+0x20).store (stackTop - 24) 8 &__libc_start+0x78

/-! ## `__libc_start` (`src/libc/syscall.c`)

```
4000f6a8: addi sp,sp,-16          4000f6f0: ld   a5,0(a2)
          lui  a5,0xffe00                   bgeu a3,a5,4000f704
          sd   ra,8(sp)                     j    4000f720
          srli a5,a5,0x11         4000f6fc: addi a5,a5,1
          bltu a5,a0,4000f720               bltu a3,a5,4000f720
          li   a5,1               4000f704: lbu  a4,0(a5)
          slli a5,a5,0x2f                   bnez a4,4000f6fc
          sub  a5,a5,a0                     addi a6,a6,1
          ld   a7,0(a0)                     addi a2,a2,8
          srli a5,a5,0x3                    bne  a7,a6,4000f6f0
          addi a5,a5,-2           4000f718: mv   a0,a7
          bltu a5,a7,4000f720               jal  __libc_start_main
          addi a1,a0,8            4000f720: li   a0,127
          li   a3,-1                        jal  _Exit
          mv   a2,a1
          li   a6,0
          srli a3,a3,0x11
          beqz a7,4000f718
```
-/

theorem toNat_add_ofNat' {a : Addr} {i : Nat} (h : a.toNat + i < 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- `2^47 - 1`, the highest address `__libc_start` lets the program read. -/
abbrev topM1 : BitVec 64 := 0x7FFFFFFFFFFF#64

/-- `__libc_start`'s failure exit `_Exit(127)`. -/
theorem start_fail (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0) :
    Wp ok n ⟨&__libc_start+0x78#64, x, f, μ, os⟩ := by
  wp_step; wp_step
  exact exit_spec n _ f μ os (by simpa using hx0)

theorem dataAddr_mid {a : Addr} {n : Nat} (hn : 0 < n) (ha : a.toNat % n = 0) (hlo : 2 ^ 37 ≤ a.toNat)
    (ht : a.toNat + n ≤ 2 ^ 47) : DataAddr a n := by
  have : n < 2 ^ 64 := by omega
  refine ⟨?_, .inr ⟨?_, ?_⟩⟩
  · apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt this]; exact ha
  · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  · rw [BitVec.lt_def]; simp only [BitVec.toNat_ofNat]; omega

theorem byte_ok {μ : Mem} {a : Addr} {c : Cell} (hlo : 2 ^ 37 ≤ a.toNat) (ht : a.toNat < 2 ^ 47)
    (hc : μ a = some c) (hr : c.perm.r = true) :
    DataAddr a 1 ∧ (∃ v, μ.load a 1 = some v) ∧ μ.readable a 1 :=
  ⟨dataAddr_mid (by omega) (Nat.mod_one _) hlo (by omega), load_one_some hc,
    ⟨by omega, fun i hi => ⟨c, by rw [show i = 0 by omega]; simpa using hc, hr⟩⟩⟩

/-- The inner loop: scan the string at `p` (of length `len`) for its NUL,
failing if it reaches `2^47`. -/
theorem start_inner (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (p : Addr) (len : Nat)
    (hlo : 2 ^ 37 ≤ p.toNat)
    (hb : ∀ j ≤ len, ∃ c : Cell, μ (p + BitVec.ofNat 64 j) = some c ∧ c.perm.r = true ∧
      (c.val = 0 ↔ j = len)) :
    ∀ m j (x : Nat → BitVec 64), len - j = m → j ≤ len → x 0 = 0 → x 13 = topM1 →
    x 15 = p + BitVec.ofNat 64 j → p.toNat + j < 2 ^ 47 →
    (∀ x', Clobbers x x' [14, 15] → p.toNat + len < 2 ^ 47 →
      Wp ok n ⟨&__libc_start+0x64#64, x', f, μ, os⟩) →
    Wp ok n ⟨&__libc_start+0x5c#64, x, f, μ, os⟩ := by
  intro m
  induction m with
  | zero =>
    intro j x hm hj hx0 h13 h15 hjt k
    have hjl : j = len := by omega
    subst hjl
    obtain ⟨c, hc, hr, hz⟩ := hb j (Nat.le_refl _)
    wp_step; wp_step
    rotate_left
    · rw [h15]; exact byte_ok (by rw [toNat_add_ofNat'] <;> omega) (by rw [toNat_add_ofNat'] <;> omega) hc hr
    rw [h15, load_one hc, if_neg (by rw [Decidable.not_not, setWidth_byte_eq_zero]; exact hz.mpr rfl)]
    exact k _ (by clobbers) hjt
  | succ m ih =>
    intro j x hm hj hx0 h13 h15 hjt k
    obtain ⟨c, hc, hr, hz⟩ := hb j hj
    wp_step; wp_step
    rotate_left
    · rw [h15]; exact byte_ok (by rw [toNat_add_ofNat'] <;> omega) (by rw [toNat_add_ofNat'] <;> omega) hc hr
    have hjl : j ≠ len := by omega
    rw [h15, load_one hc, if_pos (by rw [setWidth_byte_eq_zero]; exact fun h => hjl (hz.mp h))]
    wp_step; wp_step
    have e : (x 15 + 1#64).toNat = p.toNat + j + 1 := by
      rw [h15, BitVec.toNat_add, toNat_add_ofNat' (by omega)]; simp; omega
    by_cases hc' : p.toNat + j + 1 < 2 ^ 47
    · rw [if_neg (by rw [h13, BitVec.lt_def, e]; simp; omega)]
      refine ih (j + 1) (updX (updX x 14 (BitVec.setWidth 64 c.val)) 15 (x 15 + 1#64)) (by omega) (by omega) (by simpa using hx0) (by simpa using h13)
        (by simp (disch := decide) only [updX_same]; rw [h15]; apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]; simp; omega) (by omega) fun x' hx' h => ?_
      exact k x' (Clobbers.trans (by clobbers) hx') h
    · rw [if_pos (by rw [h13, BitVec.lt_def, e]; simp; omega)]
      exact start_fail n _ f μ os (by simpa using hx0)

/-- The outer loop: check each `argv[i]` pointer and string, for `i` from `i` to `N`. -/
theorem start_outer (n : Nat) (f : Nat → BitVec 64) (μ : Mem) (os : OS) (S : Addr) (N : Nat)
    (ls : Nat → Nat) (hS : S.toNat + 8 * (N + 2) ≤ 2 ^ 47) (hS8 : S.toNat % 8 = 0)
    (hSlo : 2 ^ 37 ≤ S.toNat)
    (hp : ∀ i < N, ∃ p : Addr, μ.load (S + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p ∧
      μ.readable (S + BitVec.ofNat 64 (8 * (i + 1))) 8 ∧ 2 ^ 37 ≤ p.toNat ∧
      ∀ j ≤ ls i, ∃ c : Cell, μ (p + BitVec.ofNat 64 j) = some c ∧ c.perm.r = true ∧
        (c.val = 0 ↔ j = ls i)) :
    ∀ m i (x : Nat → BitVec 64), N - i = m → i < N → x 0 = 0 → x 13 = topM1 →
    x 12 = S + BitVec.ofNat 64 (8 * (i + 1)) → x 16 = BitVec.ofNat 64 i → x 17 = BitVec.ofNat 64 N →
    (∀ x', Clobbers x x' [12, 14, 15, 16] →
      (∀ i', i ≤ i' → i' < N → ∀ p, μ.load (S + BitVec.ofNat 64 (8 * (i' + 1))) 8 = some p →
        p.toNat + ls i' < 2 ^ 47) →
      Wp ok n ⟨&__libc_start+0x70#64, x', f, μ, os⟩) →
    Wp ok n ⟨&__libc_start+0x48#64, x, f, μ, os⟩ := by
  intro m
  induction m with
  | zero => intro i x hm hi; omega
  | succ m ih =>
    intro i x hm hi hx0 h13 h12 h16 h17 k
    obtain ⟨p, hl, hrd, hplo, hb⟩ := hp i hi
    have ha : (S + BitVec.ofNat 64 (8 * (i + 1))).toNat = S.toNat + 8 * (i + 1) :=
      toNat_add_ofNat' (by omega)
    wp_step; wp_step
    rotate_left
    · rw [h12]
      exact ⟨dataAddr_mid (by omega) (by rw [ha]; omega) (by omega) (by omega), ⟨_, hl⟩, hrd⟩
    rw [h12, hl, Option.getD_some]
    by_cases hpt : p.toNat < 2 ^ 47
    · rw [if_pos (by rw [h13, BitVec.lt_def]; simp; omega)]
      refine start_inner n f μ os p (ls i) hplo hb _ 0 (updX x 15 p) rfl (Nat.zero_le _)
        (by simpa using hx0) (by simpa using h13) (by simp (disch := decide) only [updX_same]; simp)
        (by omega) fun x' hx' hend => ?_
      wp_step; wp_step; wp_step
      have e16 : x' 16 = BitVec.ofNat 64 i := by rw [hx' 16 (by decide)]; simpa using h16
      have e17 : x' 17 = BitVec.ofNat 64 N := by rw [hx' 17 (by decide)]; simpa using h17
      have e12 : x' 12 = S + BitVec.ofNat 64 (8 * (i + 1)) := by rw [hx' 12 (by decide)]; simpa using h12
      have hcl : Clobbers x (updX (updX x' 16 (x' 16 + 1#64)) 12 (x' 12 + 8#64)) [12, 14, 15, 16] :=
        Clobbers.trans (Clobbers.trans (by clobbers) (hx'.mono (by simp))) (by clobbers)
      have hN : N < 2 ^ 64 := by omega
      by_cases hlast : i + 1 = N
      · rw [if_neg (by rw [Decidable.not_not, e16, e17, ofNat_add_one, hlast])]
        refine k _ hcl fun i' h1 h2 q hq => ?_
        have : i' = i := by omega
        subst this
        rw [hl, Option.some.injEq] at hq; subst hq; exact hend
      · rw [if_pos (by
          rw [e16, e17, ofNat_add_one]; intro h
          have := congrArg BitVec.toNat h; simp at this; omega)]
        refine ih (i + 1) _ (by omega) (by omega) (by simp (disch := decide) only [updX_ne]; rw [hx' 0 (by decide)]; simpa using hx0) (by simp (disch := decide) only [updX_ne]; rw [hx' 13 (by decide)]; simpa using h13)
          ?_ ?_ ?_ fun x'' hx'' hall => k x'' (Clobbers.trans hcl (hx''.mono (by simp))) fun i' h1 h2 q hq => ?_
        · simp (disch := decide) only [updX_same]; rw [e12]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_add, toNat_add_ofNat' (by omega), toNat_add_ofNat' (by omega)]; simp; omega
        · simp (disch := decide) only [updX_same, updX_ne]; rw [e16, ofNat_add_one]
        · simp (disch := decide) only [updX_ne]; exact e17
        · rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
          · exact hall i' h1 h2 q hq
          · rw [hl, Option.some.injEq] at hq; subst hq; exact hend
    · rw [if_neg (by rw [h13, BitVec.lt_def]; simp; omega)]
      wp_step
      exact start_fail n _ f μ os (by simpa using hx0)

theorem store_high {μ : Mem} {b a : Addr} {w : BitVec (8 * 8)} (hb : b.toNat + 8 ≤ 2 ^ 37)
    (ha : 2 ^ 37 ≤ a.toNat) : μ.store b 8 w a = μ a := by
  rw [store_apply, if_neg]
  simp only [inRange, decide_eq_true_eq, Nat.not_lt]
  rw [BitVec.toNat_sub]; have := a.isLt; omega

theorem load_high {μ : Mem} {b a : Addr} {w : BitVec (8 * 8)} (hb : b.toNat + 8 ≤ 2 ^ 37)
    (ha : 2 ^ 37 ≤ a.toNat) (ha' : a.toNat + 8 ≤ 2 ^ 64) : (μ.store b 8 w).load a 8 = μ.load a 8 :=
  load_store_disjoint w ha' (by omega) (by omega)

theorem top_rw {μ : Mem} (hd : dataSegment.loaded μ) (off : Nat) (h : off + 8 ≤ 0x4026230) :
    μ.readable (dataSegment.vaddr + BitVec.ofNat 64 off) 8 ∧
      μ.writable (dataSegment.vaddr + BitVec.ofNat 64 off) 8 :=
  ⟨Segment.loaded_can hd (p := Perm.r) rfl off 8 h (by decide),
    Segment.loaded_can hd (p := Perm.w) rfl off 8 h (by decide)⟩

/-- Clamping the end of the initial stack to `2^47` once `__libc_start` has
checked the frame and the strings. -/
theorem StackFrame.clamp {μ : Mem} {sp lo hi : Addr} {argv : List (List Byte)}
    (h : StackFrame μ sp lo hi argv) (hsp : sp.toNat + 8 * (argv.length + 2) ≤ 2 ^ 47)
    (hstr : ∀ i (hi : i < argv.length) (p : Addr),
      μ.load (sp + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p → p.toNat + argv[i].length < 2 ^ 47) :
    StackFrame μ sp lo (BitVec.ofNat 64 (min hi.toNat (2 ^ 47))) argv := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have e : (BitVec.ofNat 64 (min hi.toNat (2 ^ 47))).toNat = min hi.toNat (2 ^ 47) := by
    simp only [BitVec.toNat_ofNat]; omega
  refine ⟨h1, ?_, h3, h4, ?_, fun x hx hx' => h6 x hx (by omega), h7, fun i hi => ?_, h9, h10⟩
  · rw [e]; unfold Sys.taskTop; omega
  · rw [e]; omega
  · obtain ⟨p, hl, hc, hp1, hp2⟩ := h8 i hi
    have := hstr i hi p hl
    exact ⟨p, hl, hc, hp1, by rw [e]; omega⟩

/-- **Start-up**: `BinarySafeOn P` (and the output bound `ok`) follows from the
safety of `main` on every `MainEntry P` state. -/
theorem binaryOut_of_main {P : List (List Byte) → Prop} (h0 : ok [])
    (h : ∀ n s, MainEntry P s → Wp ok n s) :
    BinarySafeOn P ∧ OutputOn P ok entry segments := by
  refine binaryOut_of_wp h0 fun argv fs σ hp hi n => ?_
  obtain ⟨sp₀, lo, hi', hr, hs, hf, hsane, hcl, hz, hos⟩ := hi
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
  have hd := hs dataSegment (by simp [segments])
  obtain ⟨hlo, hhi, hsp16, hlsp, hsphi, hcells, hargc, hargs, hnull, hN31⟩ := id hf
  have hcan : ∀ (a : Addr) m, lo.toNat ≤ a.toNat → a.toNat + m ≤ hi'.toNat → σ.mem.readable a m :=
    fun a m h1 h2 => ⟨by unfold Sys.taskTop at hhi; omega, fun i hi => by
      obtain ⟨v, hv⟩ := hcells (a + BitVec.ofNat 64 i) (by rw [toNat_add_ofNat'] <;> unfold Sys.taskTop at hhi <;> omega)
        (by rw [toNat_add_ofNat'] <;> unfold Sys.taskTop at hhi <;> omega)
      exact ⟨_, hv, rfl⟩⟩
  unfold entry
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step; wp_step; wp_step; wp_step; wp_step
  rotate_left
  · refine ⟨by unfold DataAddr; decide, ?_⟩
    rw [show (1141137960#64 : Addr) = dataSegment.vaddr + BitVec.ofNat 64 (0x4026230 - 8) by decide]
    exact top_rw hd _ (by decide)
  have hb8 : (1141137960#64 : Addr).toNat + 8 ≤ 2 ^ 37 := by decide
  have hl1 : ∀ a : Addr, lo.toNat ≤ a.toNat → a.toNat + 8 ≤ 2 ^ 64 →
      (σ.mem.store (1141137960#64) 8 1073791644#64).load a 8 = σ.mem.load a 8 :=
    fun a h1 h2 => load_high hb8 (by omega) h2
  have hr1 : ∀ (a : Addr) m, lo.toNat ≤ a.toNat → a.toNat + m ≤ hi'.toNat →
      (σ.mem.store (1141137960#64) 8 1073791644#64).readable a m :=
    fun a m h1 h2 => (can_store_iff _).2 (hcan a m h1 h2)
  have hc1 : ∀ a : Addr, lo.toNat ≤ a.toNat →
      (σ.mem.store (1141137960#64) 8 1073791644#64) a = σ.mem a :=
    fun a h1 => store_high hb8 (by omega)
  rw [hx2]
  generalize hμ1 : σ.mem.store (1141137960#64) 8 1073791644#64 = μ₁ at hl1 hr1 hc1 ⊢
  by_cases hS : 2 ^ 47 < sp₀.toNat + 16
  · rw [if_pos (by rw [BitVec.lt_def]; simp; omega)]
    exact start_fail n _ f _ _ (by simpa using hx0)
  rw [if_neg (by rw [BitVec.lt_def]; simp; omega)]
  have hSt : sp₀.toNat + 8 ≤ 2 ^ 64 := by omega
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rotate_left
  · exact ⟨dataAddr_mid (by omega) (by omega) (by omega) (by omega), ⟨_, by rw [hl1 _ hlsp hSt]; exact hargc⟩,
      hr1 _ _ hlsp (by omega)⟩
  rw [hl1 _ hlsp hSt, hargc, Option.getD_some]
  have ecnd : ((1#64 <<< 47#6 - sp₀) >>> 3#6 + 18446744073709551614#64).toNat =
      (2 ^ 47 - sp₀.toNat) / 8 - 2 := by
    have : (1#64 <<< 47#6 - sp₀).toNat = 2 ^ 47 - sp₀.toNat := by
      rw [BitVec.toNat_sub]; simp; omega
    have h2 : ((1#64 <<< 47#6 - sp₀) >>> 3#6).toNat = (2 ^ 47 - sp₀.toNat) / 8 := by
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, this, Nat.shiftRight_eq_div_pow]; rfl
    rw [BitVec.toNat_add, h2]; simp; omega
  have eN : (BitVec.ofNat 64 argv.length).toNat = argv.length := by simp; omega
  by_cases hN : 2 ^ 47 < sp₀.toNat + 8 * (argv.length + 2)
  · rw [if_pos (by rw [BitVec.lt_def, ecnd, eN]; omega)]
    exact start_fail n _ f _ _ (by simpa using hx0)
  rw [if_neg (by rw [BitVec.lt_def, ecnd, eN]; omega)]
  have tail : ∀ x' : Nat → BitVec 64, x' 0 = 0 → x' 2 = 1141137952#64 → x' 3 = 1073920640#64 →
      x' 8 = 0 → x' 11 = sp₀ + 8 → x' 17 = BitVec.ofNat 64 argv.length →
      (∀ i, i < argv.length → ∀ p, μ₁.load (sp₀ + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p →
        p.toNat + (argv.getD i []).length < 2 ^ 47) →
      Wp ok n ⟨&__libc_start+0x70#64, x', f, μ₁, σ.os⟩ := by
    intro x' h0 h2 h3 h8 h11 h17 hstr
    wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
    rotate_left
    · rw [← hμ1]; refine ⟨by unfold DataAddr; decide, ?_⟩
      unfold readable writable; rw [can_store_iff, can_store_iff]
      rw [show (1141137944#64 : Addr) = dataSegment.vaddr + BitVec.ofNat 64 (0x4026230 - 24) by decide]
      exact top_rw hd _ (by decide)
    have hclamp := StackFrame.clamp hf (by omega) fun i hi q hq => by
      have := hstr i hi q (by
        rw [hl1 _ (by rw [toNat_add_ofNat'] <;> omega) (by rw [toNat_add_ofNat'] <;> omega)]; exact hq)
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    refine h n _ ⟨rfl, by simp [h0], rfl, rfl, by simp (disch := decide) [h3], by simp (disch := decide) [h8],
      argv, fs, σ.mem, sp₀, lo, _, hp, hs, hclamp, by unfold Sys.userTop; simp; omega, hsane, hcl, hz, hos,
      by simp (disch := decide) [h17], by simp (disch := decide) [h11], by rw [← hμ1]; rfl⟩
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  by_cases hN0 : argv.length = 0
  · rw [if_pos (by simp [hN0])]
    exact tail _ (by simp [hx0]) (by simp (disch := decide)) (by simp (disch := decide))
      (by simp (disch := decide)) (by simp (disch := decide)) (by simp (disch := decide))
      fun i hi => absurd hi (by omega)
  rw [if_neg (by intro h; have := congrArg BitVec.toNat h; simp at this; omega)]
  have hp' : ∀ i < argv.length, ∃ p : Addr, μ₁.load (sp₀ + BitVec.ofNat 64 (8 * (i + 1))) 8 = some p ∧
      μ₁.readable (sp₀ + BitVec.ofNat 64 (8 * (i + 1))) 8 ∧ 2 ^ 37 ≤ p.toNat ∧
      ∀ j ≤ (argv.getD i []).length, ∃ c : Cell, μ₁ (p + BitVec.ofNat 64 j) = some c ∧ c.perm.r = true ∧
        (c.val = 0 ↔ j = (argv.getD i []).length) := by
    intro i hi
    have hg : argv.getD i [] = argv[i] := by simp [List.getD_eq_getElem?_getD, hi]
    rw [hg]
    obtain ⟨q, hl, hcs, hq1, hq2⟩ := hargs i hi
    have hA := toNat_add_ofNat' (a := sp₀) (i := 8 * (i + 1)) (by unfold Sys.taskTop at hhi; omega)
    refine ⟨q, by rw [hl1 _ (by omega) (by omega)]; exact hl, hr1 _ _ (by omega) (by omega), by omega,
      fun j hj => ?_⟩
    obtain ⟨c, hc, hz'⟩ := cstring_byte hcs j hj
    obtain ⟨c', hc', hr'⟩ := (cstring_readable hcs j hj).2 0 (by omega)
    rw [BitVec.add_zero, hc] at hc'
    cases hc'
    have hqj := toNat_add_ofNat' (a := q) (i := j) (by unfold Sys.taskTop at hhi; omega)
    exact ⟨c, by rw [hc1 _ (by omega)]; exact hc, hr', hz'⟩
  refine start_outer n f μ₁ σ.os sp₀ argv.length (fun i => (argv.getD i []).length) (by omega) (by omega)
    (by omega) hp' _ 0 _ rfl (by omega) (by simp [hx0]) (by simp (disch := decide)) (by simp (disch := decide))
    (by simp (disch := decide)) (by simp (disch := decide)) fun x' hx' hall => ?_
  refine tail x' ?_ ?_ ?_ ?_ ?_ ?_ fun i hi q hq => hall i (Nat.zero_le _) hi q hq
  all_goals first
    | (rw [hx' 0 (by decide)]; simp [hx0])
    | (rw [hx' _ (by decide)]; simp (disch := decide))

theorem binarySafe_of_main {P : List (List Byte) → Prop} (h : ∀ n s, MainEntry P s → Wp (fun _ => True) n s) :
    BinarySafeOn P :=
  (binaryOut_of_main trivial h).1

end SafeJIT.Image
