/-
The syscall wrappers of `src/libc/syscall.c` in the separation logic.

Each wrapper performs one `ecall` and then, like `__syscall_ret`, maps a
kernel error `r ∈ [-4095, -1]` to `errno = -r` and the result `-1`.  `errno`
is an owned global.
-/
import SafeJIT.RV.Sep.Intf.LibcSys
import SafeJIT.RV.Prog.Spec
import SafeJIT.RV.Sep.Sys
import SafeJIT.RV.Sep.Tactic

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

/-- The `int` result of a wrapper: `(int)__syscall_ret(r)`. -/
def sysRetInt (r : BitVec 64) : BitVec 64 := (sysRetVal r).setWidth 32 |>.signExtend 64

omit G in
theorem MmapOk.not_failed {v : Addr} {L : Nat} (h : MmapOk v L) : ¬ sysFailed v := by
  have := h.2.1; simp only [Sys.userTop] at this; unfold sysFailed; bv_omega

omit G in
theorem MmapK.not_failed {v : Addr} {N : Nat} (h : MmapK v N) : ¬ sysFailed v := by
  have := h.2.1; simp only [Sys.taskTop] at this; unfold sysFailed; bv_omega

omit G in
theorem le_pageUp (n : Nat) : n ≤ pageUp n := by simp only [pageUp, pageSize]; omega

spec_holds mmap_spec := by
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

spec_holds munmap_spec := by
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

spec_holds mprotect_spec := by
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

spec_holds clock_gettime_spec := by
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

spec_holds flush_icache_spec := by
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

spec_holds syscall_spec := by
  iintro #Hc K
  sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc; sl_step Hc
  unfold syscallRegs
  iexact K

spec_holds syscall_ret_spec := by
  iintro #Hc He K
  sl_errno (x 10)
  · iapply K $$ He %_ []
    ipureintro
    exact ⟨by clobbers, by simp [sysRetVal, hf]⟩
  · iapply K $$ He %_ []
    ipureintro
    exact ⟨by clobbers, by simp [sysRetVal, hf]⟩

end SafeJIT.Sep
