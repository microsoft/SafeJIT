/-
The syscall wrappers of `src/libc/syscall.c` in the separation logic.

Each wrapper performs one `ecall` and then, like `__syscall_ret`, maps a
kernel error `r ∈ [-4095, -1]` to `errno = -r` and the result `-1`.  `errno`
is an owned global.
-/
import SafeJIT.Prog.Spec
import SafeJIT.Sep.Sys
import SafeJIT.Sep.Tactic

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The global pointer `gp` of the image. -/
abbrev gpAddr : Addr := &global_pointer#64
abbrev errnoAddr : Addr := &errno#64

/-- Ownership of `errno`. -/
def errno : IP := iprop(∃ w : BitVec (8 * 4), ptsN errnoAddr (.own 1) rwPerm 4 w)

/-- `__syscall_ret` reports a kernel error `r ∈ [-4095, -1]`. -/
def sysFailed (r : BitVec 64) : Prop := r + 4095#64 ≤ 4094#64

instance (r : BitVec 64) : Decidable (sysFailed r) := by unfold sysFailed; infer_instance

/-- The result of `__syscall_ret r`. -/
def sysRetVal (r : BitVec 64) : BitVec 64 := if sysFailed r then -1 else r

/-- The `int` result of a wrapper: `(int)__syscall_ret(r)`. -/
def sysRetInt (r : BitVec 64) : BitVec 64 := (sysRetVal r).setWidth 32 |>.signExtend 64

omit G in
theorem sysFailed_iff (r : BitVec 64) : sysFailed r ↔ Sys.isErr r := by
  unfold sysFailed Sys.isErr
  constructor
  · intro h; exact ⟨(0 - r).toNat, by bv_omega, by bv_omega, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_decide⟩
  · rintro ⟨e, h1, h2, rfl⟩; bv_omega

omit G in
theorem MmapOk.not_failed {v : Addr} {L : Nat} (h : MmapOk v L) : ¬ sysFailed v := by
  have := h.2.1; simp only [Sys.userTop] at this; unfold sysFailed; bv_omega

theorem errno_intro {w : BitVec (8 * 4)} : ptsN errnoAddr (.own 1) rwPerm 4 w ⊢ errno := by
  unfold errno; iintro H; iexists w; iexact H

theorem errno_open : errno ⊢ ∃ w : BitVec (8 * 4), ptsN errnoAddr (.own 1) rwPerm 4 w := by
  unfold errno; exact .rfl

set_option hygiene false in
/-- The `__syscall_ret` tail of a wrapper on the result `v`, up to its `ret`:
splits on `hf : sysFailed v`, storing `errno` (`He`) on failure. -/
macro "sl_errno" v:term : tactic => `(tactic| (
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  by_cases hf : sysFailed $v
  rw [if_pos (by unfold sysFailed at hf; bv_decide)]
  sl_step Hc
  ihave He := errno_open $$ He
  icases He with ⟨%w, He⟩
  sl_step Hc with He
  ihave He := errno_intro $$ He
  sl_step Hc
  sl_step Hc
  rotate_left
  rw [if_neg (by unfold sysFailed at hf; bv_decide)]
  repeat sl_step Hc
  rotate_left))

omit G in
theorem MmapK.not_failed {v : Addr} {N : Nat} (h : MmapK v N) : ¬ sysFailed v := by
  have := h.2.1; simp only [Sys.taskTop] at this; unfold sysFailed; bv_omega

omit G in
theorem le_pageUp (n : Nat) : n ≤ pageUp n := by simp only [pageUp, pageSize]; omega

/-- `mmap(0, len, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`: `-1`, or fresh zeroed
pages below `Sys.userTop` (a mapping reaching above it is unmapped again and
reported as `ENOMEM`). -/
theorem mmap_spec (x f : Nat → BitVec 64) (os : OS) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (ha : x 10 = 0) (hlen : 0 < (x 11).toNat) (hfl : (x 13).toNat = Sys.MAP_PRIVATE_ANON)
    (hfd : x 14 = -1) (hof : x 15 = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗
      (∀ v L x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 16, 17] ∧ x' 10 = v ∧
          ((v = -1 ∧ L = 0) ∨ (MmapOk v L ∧ L = pageUp (x 11).toNat))⌝ -∗
        bytesAt v (Perm.ofProt (x 12)) (List.replicate L 0) -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&mmap#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He K
  sl_step Hc
  sl_ecall Hc as Hi htx
  iapply (wp_sys_mmap htx (by sl_simp) (by sl_simp; exact ha) (by sl_simp; exact hlen)
    (by sl_simp; exact hfl) (by sl_simp; exact hfd) (by sl_simp; exact hof)) $$ Hi Hos
  iintro %v %L %hv Hb Hos
  sl_simp at hv
  sl_simp
  iterate 7 sl_step Hc
  by_cases hf : sysFailed v
  · rw [if_pos (by unfold sysFailed at hf; bv_decide)]
    rcases hv with ⟨_, rfl⟩ | ⟨hok, _⟩
    rotate_left; · exact absurd hf hok.not_failed
    sl_step Hc
    ihave He := errno_open $$ He
    icases He with ⟨%w, He⟩
    sl_step Hc with He
    ihave He := errno_intro $$ He
    iterate 4 sl_step Hc
    have hv : (-1 : BitVec 64) = -1 ∧ 0 = 0 := ⟨rfl, rfl⟩
    ihave Hb := bytesQ_nil_move (b := -1) (bs := List.replicate 0 0) rfl $$ Hb
    iapply K $$ %(-1) %0 %_ [] Hb Hos He
    ipureintro
    refine ⟨by clobbers, by simp, .inl hv⟩
  rw [if_neg (by unfold sysFailed at hf; bv_decide)]
  rcases hv with ⟨herr, rfl⟩ | ⟨hok, hL⟩
  · exact absurd ((sysFailed_iff v).2 herr) hf
  have hN := hok.2.1
  have hal := hok.1
  have hpu := le_pageUp (x 11).toNat
  simp only [Sys.taskTop] at hN
  iterate 4 sl_step Hc
  have h47 : (1#64 <<< 47#6).toNat = 2 ^ 47 := by decide
  by_cases hhi : v.toNat + (x 11).toNat ≤ 2 ^ 47
  · rw [if_neg (by bv_omega)]
    iterate 2 sl_step Hc
    have hva : v.toNat % 4096 = 0 := by simpa [Sys.pageAligned, pageSize] using hal
    have hup : v.toNat + pageUp (x 11).toNat ≤ Sys.userTop := by
      simp only [pageUp, pageSize, Sys.userTop]; omega
    have hL' : L = pageUp (x 11).toNat := by
      rw [hL]; simp only [lowLen]; omega
    have hv : MmapOk v L ∧ L = pageUp (x 11).toNat :=
      ⟨⟨hal, by rw [hL']; exact hup, by rw [hL']; exact hok.2.2⟩, hL'⟩
    iapply K $$ %v %L %_ [] Hb Hos He
    ipureintro
    refine ⟨by clobbers, by simp, .inr hv⟩
  rw [if_pos (by bv_omega)]
  iterate 5 sl_step Hc
  sl_ecall Hc as Hi2 htx2
  iapply (wp_sys_munmap_low (a := v) htx2 (by sl_simp) (by sl_simp) (by sl_simp; exact hal)
    (.inr ⟨by sl_simp; simp [hL], by sl_simp; omega⟩)) $$ Hi2 Hos Hb
  iintro %v2 %bs' %- Hb Hos
  iclear Hb
  sl_simp
  sl_step Hc
  ihave He := errno_open $$ He
  icases He with ⟨%w, He⟩
  sl_step Hc with He
  ihave He := errno_intro $$ He
  iterate 3 sl_step Hc
  have hv : (-1 : BitVec 64) = -1 ∧ 0 = 0 := ⟨rfl, rfl⟩
  iapply K $$ %(-1) %0 %_ [] [] Hos He
  · ipureintro
    refine ⟨by clobbers, by simp, .inl hv⟩
  · simp only [List.replicate, bytesQ_nil]; iempintro

omit G in
theorem not_failed_zero {v : BitVec 64} (hv : Sys.isErr v ∨ v = 0) (hf : ¬ sysFailed v) : v = 0 :=
  hv.resolve_left fun h => hf ((sysFailed_iff v).2 h)

/-- `munmap(addr, len)` of an owned, page-aligned mapping. -/
theorem munmap_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (bs : List Byte) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hal : Sys.pageAligned (x 10)) (hlen : bs.length = (x 11).toNat)
    (hpg : bs.length % pageSize = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (x 10) p bs -∗
      (∀ bs' x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 17] ∧
          ((x' 10 = -1 ∧ bs' = bs) ∨ (x' 10 = 0 ∧ bs' = []))⌝ -∗
        bytesAt (x 10) p bs' -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&munmap#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He Hb K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_ecall Hc as Hi htx
  iapply (wp_sys_munmap (a := x 10) htx (by sl_simp) (by sl_simp) (by sl_simp; exact hal) (by sl_simp; exact hlen) hpg)
    $$ Hi Hos Hb
  iintro %v %bs' %hv Hb Hos
  sl_simp at hv
  sl_simp
  sl_errno v
  · have hb : bs' = bs := by
      rcases hv with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact h
      · exact absurd hf (by decide)
    iapply K $$ %bs' %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inl ⟨by simp, hb⟩⟩
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ bs' = [] := by
      rcases hv with ⟨h, _⟩ | h
      · exact absurd ((sysFailed_iff v).2 h) hf
      · exact h
    iapply K $$ %([] : List Byte) %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inr ⟨by simp, rfl⟩⟩

/-- `mprotect(addr, len, prot)` of an owned, page-aligned mapping. -/
theorem mprotect_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (bs : List Byte) (hx0 : x 0 = 0)
    (hgp : x 3 = gpAddr) (hal : Sys.pageAligned (x 10)) (hlen : bs.length = (x 11).toNat)
    (hpg : bs.length % pageSize = 0) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesAt (x 10) p bs -∗
      (∀ p' x', ⌜Clobbers x x' [10, 13, 14, 15, 17] ∧
          ((x' 10 = -1 ∧ p' = p) ∨ (x' 10 = 0 ∧ p' = Perm.ofProt (x 12)))⌝ -∗
        bytesAt (x 10) p' bs -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&mprotect#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He Hb K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_ecall Hc as Hi htx
  iapply (wp_sys_mprotect (a := x 10) htx (by sl_simp) (by sl_simp) (by sl_simp; exact hal) (by sl_simp; exact hlen) hpg)
    $$ Hi Hos Hb
  iintro %v %p' %hv Hb Hos
  sl_simp at hv
  sl_simp
  sl_errno v
  · have hp : p' = p := by
      rcases hv with ⟨_, h⟩ | ⟨rfl, _⟩
      · exact h
      · exact absurd hf (by decide)
    iapply K $$ %p' %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inl ⟨by simp, hp⟩⟩
  · obtain ⟨rfl, rfl⟩ : v = 0 ∧ p' = Perm.ofProt (x 12) := by
      rcases hv with ⟨h, _⟩ | h
      · exact absurd ((sysFailed_iff v).2 h) hf
      · exact h
    iapply K $$ %_ %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inr ⟨by simp, rfl⟩⟩

/-- `clock_gettime(clk, ts)` into an owned 16-byte `ts`. -/
theorem clock_gettime_spec (x f : Nat → BitVec 64) (os : OS) (p : Perm) (w : BitVec (8 * 16))
    (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = true) (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ ptsN (x 11) (.own 1) p 16 w -∗
      (∀ w' x', ⌜Clobbers x x' [10, 12, 13, 14, 15, 17] ∧ (x' 10 = -1 ∨ x' 10 = 0)⌝ -∗
        ptsN (x 11) (.own 1) p 16 w' -∗ osIs os -∗ errno -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&clock_gettime#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He Hb K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_ecall Hc as Hi htx
  iapply (wp_sys_clock_gettime (a := x 11) htx (by sl_simp) (by sl_simp) hpw) $$ Hi Hos Hb
  iintro %v %w' %hv Hos Hb
  sl_simp
  sl_errno v
  · iapply K $$ %w' %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inl (by simp)⟩
  · obtain rfl := not_failed_zero hv hf
    iapply K $$ %w' %_ [] Hb Hos He
    ipureintro
    exact ⟨by clobbers, .inr (by simp)⟩

/-- `__riscv_flush_icache(start, end, flags)`: on success the read-only bytes
`bs` become coherent with the instruction cache. -/
theorem flush_icache_spec (x f : Nat → BitVec 64) (os : OS) {dq : DFrac} {p : Perm}
    {bs : List Byte} {a : Addr} (hx0 : x 0 = 0) (hgp : x 3 = gpAddr) (hpw : p.w = false)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ osIs os -∗ errno -∗ bytesQ a dq p bs -∗
      (∀ x', ⌜Clobbers x x' [10, 13, 14, 15, 17]⌝ -∗
        ((⌜x' 10 = -1⌝ ∗ bytesQ a dq p bs) ∨
          (⌜x' 10 = 0⌝ ∗ bytesQ a .discard p bs ∗ cleanN a bs.length)) -∗
        osIs os -∗ errno -∗ WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__riscv_flush_icache#64, x, f⟩) {{ Φ }} := by
  iintro #Hc Hos He Hb K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  sl_ecall Hc as Hi htx
  iapply (wp_sys_flush_icache htx (by sl_simp) hpw) $$ Hi Hos Hb
  iintro %v Hr Hos
  sl_simp
  sl_step Hc
  sl_errno v
  · icases Hr with (⟨%hv, Hb⟩ | ⟨%hv, Hb, Hn⟩)
    · iapply K $$ %_ [] [Hb] Hos He
      · ipureintro; clobbers
      · ileft; iframe Hb; ipureintro; simp
    · subst hv; exact absurd hf (by decide)
  · icases Hr with (⟨%hv, Hb⟩ | ⟨%hv, Hb, Hn⟩)
    · exact absurd ((sysFailed_iff v).2 hv) hf
    · subst hv
      iapply K $$ %_ [] [Hb Hn] Hos He
      · ipureintro; clobbers
      · iright; iframe Hb Hn; ipureintro; simp

/-! ## `syscall` and `__syscall_ret`

`syscall(n, a, …)` shifts its arguments into place and executes its `ecall`
(at `&__syscall+0x1c`, followed by `ret`); the caller applies the rule of `Sep.Sys`
for its syscall there.
-/

/-- The registers at the `ecall` of `syscall(n, a0, …, a5)`. -/
def syscallRegs (x : Nat → BitVec 64) : Nat → BitVec 64 :=
  updX (updX (updX (updX (updX (updX (updX x 17 (x 10)) 10 (x 11)) 11 (x 12)) 12 (x 13)) 13 (x 14))
    14 (x 15)) 15 (x 16)

theorem syscall_spec (x f : Nat → BitVec 64) (Φ : Byte → IP) :
    ⊢ textCode -∗ WP (AExpr.run ⟨&__syscall+0x1c#64, syscallRegs x, f⟩) {{ Φ }} -∗
      WP (AExpr.run ⟨&__syscall#64, x, f⟩) {{ Φ }} := by
  iintro #Hc K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  unfold syscallRegs
  iexact K

/-- `__syscall_ret(r)`: `-1` with `errno` set on a kernel error, else `r`. -/
theorem syscall_ret_spec (x f : Nat → BitVec 64) (hx0 : x 0 = 0) (hgp : x 3 = gpAddr)
    (Φ : Byte → IP) :
    ⊢ textCode -∗ errno -∗
      (errno -∗ ∀ x', ⌜Clobbers x x' [10, 14, 15] ∧ x' 10 = sysRetVal (x 10)⌝ -∗
        WP (AExpr.run ⟨x 1 &&& ~~~1#64, x', f⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&__syscall_ret#64, x, f⟩) {{ Φ }} := by
  iintro #Hc He K
  sl_errno (x 10)
  · iapply K $$ He %_ []
    ipureintro
    exact ⟨by clobbers, by simp [sysRetVal, hf]⟩
  · iapply K $$ He %_ []
    ipureintro
    exact ⟨by clobbers, by simp [sysRetVal, hf]⟩

end SafeJIT.Sep
