/-
Specifications of the syscall wrappers of `src/libc/syscall.c`.

Each wrapper performs one `ecall` under the trusted contract (`sysStep`) and
then, like `__syscall_ret`, maps a kernel error `r ∈ [-4095, -1]` to
`errno = -r` and the result `-1`.  The callers' obligations are the contract's
precondition (`hok`) and, for every outcome the contract allows, that the
text segment is intact and `errno` is still writable data memory.
-/
import JuicySteak.Prog.Start
import JuicySteak.Prog.Spec

namespace JuicySteak.Image
open JuicySteak.Proc Mem


def syscallAddr : Addr := &__syscall#64

theorem syscall_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS)
    (hok : ∃ o, sysStep (x 10) (args6 (x 11) (x 12) (x 13) (x 14) (x 15) (x 16)) μ os o)
    (k : ∀ r μ' os', sysStep (x 10) (args6 (x 11) (x 12) (x 13) (x 14) (x 15) (x 16)) μ os (.ret r μ' os') →
      textSegment.loaded μ' ∧ ∀ x', Clobbers x x' [10, 11, 12, 13, 14, 15, 17] → x' 10 = r →
        Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os'⟩) :
    Wp n ⟨syscallAddr, x, f, μ, os⟩ := by
  unfold syscallAddr
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  · exact hok
  · intro r μ' os' h
    refine ⟨(k r μ' os' h).1, ?_⟩
    wp_step
    exact (k r μ' os' h).2 _ (by clobbers) (by simp [updX])

def syscallRetAddr : Addr := &__syscall_ret#64
def errnoAddr : Addr := &errno#64

/-- `__syscall_ret` reports a kernel error `r ∈ [-4095, -1]`. -/
def sysFailed (r : BitVec 64) : Prop := r + 4095#64 ≤ 4094#64

instance (r : BitVec 64) : Decidable (sysFailed r) := by unfold sysFailed; infer_instance

theorem RW.dataAddr {μ : Mem} {a : Addr} {n : Nat} (h : RW μ a n) (hn : 0 < n) (hn' : n < 2 ^ 64)
    (hal : a % BitVec.ofNat 64 n = 0) :
    DataAddr a n ∧ μ.readable a n ∧ μ.writable a n := by
  refine ⟨⟨hal, ?_⟩, h.2⟩
  rcases h.1 with h | h
  · refine .inl ⟨?_, ?_⟩ <;> simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  · refine .inr ⟨?_, ?_⟩ <;> simp only [BitVec.lt_def, BitVec.le_def, BitVec.toNat_ofNat] <;> omega

/-- The result of `__syscall_ret r`. -/
def sysRetVal (r : BitVec 64) : BitVec 64 := if sysFailed r then -1 else r

/-- The memory after `__syscall_ret r`: `errno = -r` on failure. -/
def sysRetMem (μ : Mem) (r : BitVec 64) : Mem :=
  if sysFailed r then μ.store errnoAddr 4 ((0 - r).extractLsb' 0 32) else μ

theorem syscall_ret_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (he : RW μ errnoAddr 4)
    (k : ∀ x', Clobbers x x' [10, 14, 15] → x' 10 = sysRetVal (x 10) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, sysRetMem μ (x 10), os⟩) :
    Wp n ⟨syscallRetAddr, x, f, μ, os⟩ := by
  unfold syscallRetAddr
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  by_cases hf : sysFailed (x 10)
  · rw [if_pos (by unfold sysFailed at hf; bv_decide)]
    wp_step; wp_step; wp_step; wp_step
    · simp only [sysRetMem, if_pos hf] at k
      rw [show (BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (0#32 - BitVec.extractLsb' 0 32 (x 10)))) =
        (0 - x 10).extractLsb' 0 32 by bv_decide,
        show x 3 + 18446744073709549752#64 = errnoAddr by rw [hgp]; rfl]
      exact k _ (by clobbers) (by simp [updX, sysRetVal, hf])
    · rw [hgp]; exact he.dataAddr (by decide) (by decide) (by decide)
  · rw [if_neg (by unfold sysFailed at hf; bv_decide)]
    wp_step
    simp only [sysRetMem, if_neg hf] at k
    exact k _ (by clobbers) (by simp [updX, sysRetVal, hf])

theorem sysFailed_iff (r : BitVec 64) : sysFailed r ↔ Sys.isErr r := by
  unfold sysFailed Sys.isErr
  constructor
  · intro h; exact ⟨(0 - r).toNat, by bv_omega, by bv_omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_decide⟩
  · rintro ⟨e, h1, h2, rfl⟩; bv_omega

/-! ## The wrappers -/

/-- The `int` result of a wrapper: `(int)__syscall_ret(r)`. -/
def sysRetInt (r : BitVec 64) : BitVec 64 := (sysRetVal r).setWidth 32 |>.signExtend 64

/-- What a wrapper requires of every return outcome of its syscall. -/
def SysRet (n : Nat) (x f : Nat → BitVec 64) (rs : List Nat) (res : BitVec 64 → BitVec 64)
    (r : BitVec 64) (μ' : Mem) (os' : OS) : Prop :=
  textSegment.loaded μ' ∧ RW μ' errnoAddr 4 ∧
    ∀ x', Clobbers x x' rs → x' 10 = res r → Wp n ⟨x 1 &&& ~~~1#64, x', f, sysRetMem μ' r, os'⟩

set_option hygiene false in
/-- The error check of `__syscall_ret` on the result `r`.  Expects `hk`, `he` and `hgp`. -/
macro "sys_errno" : tactic => `(tactic| (
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  by_cases hf : sysFailed r
  · rw [if_pos (by unfold sysFailed at hf; bv_decide)]
    wp_step; wp_step; wp_step; wp_step
    · simp only [sysRetMem, if_pos hf] at hk
      rw [show BitVec.extractLsb' 0 32 (BitVec.signExtend 64 (0#32 - BitVec.extractLsb' 0 32 r)) =
        (0 - r).extractLsb' 0 32 by bv_decide,
        show x 3 + 18446744073709549752#64 = errnoAddr by rw [hgp]; rfl]
      exact hk _ (by clobbers) (by simp [updX, sysRetInt, sysRetVal, hf]; try bv_decide)
    · rw [hgp]; exact he.dataAddr (by decide) (by decide) (by decide)
  · rw [if_neg (by unfold sysFailed at hf; bv_decide)]
    repeat wp_step
    simp only [sysRetMem, if_neg hf] at hk
    exact hk _ (by clobbers) (by simp [updX, sysRetInt, sysRetVal, hf]; try bv_decide)))

set_option hygiene false in
/-- After a wrapper's `ecall`: the `__syscall_ret` tail.  Expects `k` and `hgp`. -/
macro "sys_tail" : tactic => `(tactic| (
  intro r μ' os' h
  obtain ⟨hl, he, hk⟩ := k r μ' os' h
  refine ⟨hl, ?_⟩
  sys_errno))

def mmapAddr : Addr := &mmap#64
def munmapAddr : Addr := &munmap#64
def mprotectAddr : Addr := &mprotect#64
def clockGettimeAddr : Addr := &clock_gettime#64
def flushIcacheAddr : Addr := &__riscv_flush_icache#64

/-- `mmap(a0, …, a5)`. -/
theorem mmap_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr)
    (hok : ∃ o, sysStep 222#64 (args6 (x 10) (x 11) (x 12) (x 13) (x 14) (x 15)) μ os o)
    (k : ∀ r μ' os', sysStep 222#64 (args6 (x 10) (x 11) (x 12) (x 13) (x 14) (x 15)) μ os (.ret r μ' os') →
      SysRet n x f [10, 14, 15, 17] sysRetVal r μ' os') :
    Wp n ⟨mmapAddr, x, f, μ, os⟩ := by
  unfold mmapAddr
  wp_step; wp_step
  · exact hok
  · sys_tail

/-- `munmap(a0, a1)`. -/
theorem munmap_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr)
    (hok : ∃ o, sysStep 215#64 (args6 (x 10) (x 11) 0 0 0 0) μ os o)
    (k : ∀ r μ' os', sysStep 215#64 (args6 (x 10) (x 11) 0 0 0 0) μ os (.ret r μ' os') →
      SysRet n x f [10, 12, 13, 14, 15, 17] sysRetInt r μ' os') :
    Wp n ⟨munmapAddr, x, f, μ, os⟩ := by
  unfold munmapAddr
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  · exact hok
  · sys_tail

/-- `mprotect(a0, a1, a2)`. -/
theorem mprotect_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr)
    (hok : ∃ o, sysStep 226#64 (args6 (x 10) (x 11) (x 12) 0 0 0) μ os o)
    (k : ∀ r μ' os', sysStep 226#64 (args6 (x 10) (x 11) (x 12) 0 0 0) μ os (.ret r μ' os') →
      SysRet n x f [10, 13, 14, 15, 17] sysRetInt r μ' os') :
    Wp n ⟨mprotectAddr, x, f, μ, os⟩ := by
  unfold mprotectAddr
  wp_step; wp_step; wp_step; wp_step; wp_step
  · exact hok
  · sys_tail

/-- `clock_gettime(a0, a1)`. -/
theorem clock_gettime_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr)
    (hok : ∃ o, sysStep 113#64 (args6 (x 10) (x 11) 0 0 0 0) μ os o)
    (k : ∀ r μ' os', sysStep 113#64 (args6 (x 10) (x 11) 0 0 0 0) μ os (.ret r μ' os') →
      SysRet n x f [10, 12, 13, 14, 15, 17] sysRetInt r μ' os') :
    Wp n ⟨clockGettimeAddr, x, f, μ, os⟩ := by
  unfold clockGettimeAddr
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  · exact hok
  · sys_tail

/-- `__riscv_flush_icache(a0, a1, a2)`. -/
theorem flush_icache_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr)
    (hok : ∃ o, sysStep 259#64 (args6 (x 10) (x 11) (x 12) 0 0 0) μ os o)
    (k : ∀ r μ' os', sysStep 259#64 (args6 (x 10) (x 11) (x 12) 0 0 0) μ os (.ret r μ' os') →
      SysRet n x f [10, 13, 14, 15, 17] sysRetInt r μ' os') :
    Wp n ⟨flushIcacheAddr, x, f, μ, os⟩ := by
  unfold flushIcacheAddr
  wp_step; wp_step; wp_step; wp_step; wp_step
  · exact hok
  · intro r μ' os' h
    obtain ⟨hl, he, hk⟩ := k r μ' os' h
    refine ⟨hl, ?_⟩
    wp_step
    sys_errno

/-! ## Anonymous mappings -/

/-- `[base, base+L)` is a fresh mapping the kernel may hand out: page-aligned,
unmapped, below `userTop` and outside the CLINT. -/
def MmapFresh (μ : Mem) (base : Addr) (L : Nat) : Prop :=
  base.toNat % pageSize = 0 ∧ base.toNat + L ≤ Sys.userTop ∧ μ.free base L ∧
    (base.toNat + L ≤ clintBase ∨ clintBase + clintSize ≤ base.toNat)

/-- The length of the mapping `mmap(0, len, …)` creates: `len` rounded up to pages. -/
def pageUp (len : Nat) : Nat := (len + pageSize - 1) / pageSize * pageSize

theorem loaded_mapZero {s : Segment} {μ : Mem} {b : Addr} {L : Nat} {p : Perm} (h : s.loaded μ)
    (hf : μ.free b L) : s.loaded (μ.mapZero b L p) := fun i hi => mapZero_apply_of_some hf (h i hi)

theorem RW.mapZero {μ : Mem} {a b : Addr} {m L : Nat} {p : Perm} (h : RW μ a m) (hf : μ.free b L) :
    RW (μ.mapZero b L p) a m := ⟨h.1, can_mapZero hf h.2.1, can_mapZero hf h.2.2⟩

theorem sysStep_mmap (a : Nat → BitVec 64) (μ : Mem) (os : OS) (o : SysOutcome) :
    sysStep 222#64 a μ os o ↔
      (a 0 = 0 ∧ 0 < (a 1).toNat ∧ (a 3).toNat = 0x22 ∧ a 4 = -1 ∧ a 5 = 0 ∧
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨ ∃ base : Addr, Sys.pageAligned base ∧
        base.toNat + pageUp (a 1).toNat ≤ Sys.userTop ∧ μ.free base (pageUp (a 1).toNat) ∧
        (base.toNat + pageUp (a 1).toNat ≤ clintBase ∨ clintBase + clintSize ≤ base.toNat) ∧
        o = .ret base (μ.mapZero base (pageUp (a 1).toNat) (Perm.ofProt (a 2))) os)) :=
  Iff.rfl

/-- An anonymous `mmap(0, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`: it returns `-1`
having set `errno`, or fresh zero-filled pages. -/
theorem mmap_anon_spec (n : Nat) (x f : Nat → BitVec 64) (μ : Mem) (os : OS) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (he : RW μ errnoAddr 4) (htext : textSegment.loaded μ)
    (ha0 : x 10 = 0) (hlen : 0 < (x 11).toNat) (ha3 : x 13 = 0x22#64) (ha4 : x 14 = -1) (ha5 : x 15 = 0)
    (k : ∀ x' μ', Clobbers x x' [10, 14, 15, 17] →
      (x' 10 = -1 ∧ ∃ w, μ' = μ.store errnoAddr 4 w) ∨
      (MmapFresh μ (x' 10) (pageUp (x 11).toNat) ∧
        μ' = μ.mapZero (x' 10) (pageUp (x 11).toNat) (Perm.ofProt (x 12))) →
      Wp n ⟨x 1 &&& ~~~1#64, x', f, μ', os⟩) :
    Wp n ⟨mmapAddr, x, f, μ, os⟩ := by
  have hok : ∀ o, sysStep 222#64 (args6 (x 10) (x 11) (x 12) (x 13) (x 14) (x 15)) μ os o ↔
      ((∃ r, Sys.isErr r ∧ o = .ret r μ os) ∨ ∃ base : Addr, Sys.pageAligned base ∧
        base.toNat + pageUp (x 11).toNat ≤ Sys.userTop ∧ μ.free base (pageUp (x 11).toNat) ∧
        (base.toNat + pageUp (x 11).toNat ≤ clintBase ∨ clintBase + clintSize ≤ base.toNat) ∧
        o = .ret base (μ.mapZero base (pageUp (x 11).toNat) (Perm.ofProt (x 12))) os) := by
    intro o; rw [sysStep_mmap]; simp only [args6, ha0, ha3, ha4, ha5]
    simp only [true_and, hlen, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  apply mmap_spec n x f μ os hx0 hgp
  · exact ⟨_, (hok _).2 (.inl ⟨-1, ⟨1, by decide, by decide, rfl⟩, rfl⟩)⟩
  intro r μ' os' h
  rcases (hok _).1 h with ⟨r', hr, he'⟩ | ⟨base, hal, htop, hfree, hcl, he'⟩
  · cases he'
    have hf : sysFailed r := (sysFailed_iff r).2 hr
    refine ⟨htext, he, fun x' hc hx => k x' _ hc (.inl ⟨?_, (0 - r).extractLsb' 0 32, ?_⟩)⟩
    · rw [hx, sysRetVal, if_pos hf]
    · rw [sysRetMem, if_pos hf]
  · cases he'
    have hf : ¬ sysFailed r := by
      unfold sysFailed; simp only [Sys.userTop] at htop; bv_omega
    refine ⟨loaded_mapZero htext hfree, he.mapZero hfree, fun x' hc hx => k x' _ hc (.inr ?_)⟩
    rw [hx, sysRetVal, if_neg hf, sysRetMem, if_neg hf]
    exact ⟨⟨by simpa [Sys.pageAligned] using hal, htop, hfree, hcl⟩, rfl⟩

end JuicySteak.Image
