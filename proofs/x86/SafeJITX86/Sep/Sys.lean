/-
Syscall rules for the x86 separation logic.

The neutral ghost-state lemmas (`bytes_alloc`, `bytes_free`, `osIs_agree`) are
shared with RV64 (`SafeJIT.Sep.Bytes`).  x86's `mmap` contract already keeps
the whole mapping below `Sys.userTop`, so unlike RV64 the proof owns all of it.
-/
import SafeJITX86.Sep.Rules

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Byte Mem OS Cell Perm pageSize)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- A successful `mmap` of `N` bytes at `v`. -/
def MmapOk (v : Addr) (N : Nat) : Prop :=
  SafeJIT.Proc.Sys.pageAligned v ∧ v.toNat + N ≤ Sys.userTop

variable [G : EngineGS]

/-- **`mmap(NULL, n, prot, MAP_PRIVATE|MAP_ANONYMOUS, -1, 0)`**: on success, the
fresh zero pages. -/
theorem wp_sys_mmap {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP}
    {os : OS} (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 9#64) (ha : sysArg f 0 = 0) (hlen : 0 < (sysArg f 1).toNat)
    (hfl : (sysArg f 3).toNat = SafeJIT.Proc.Sys.MAP_PRIVATE_ANON) (hfd : sysArg f 4 = -1)
    (hof : sysArg f 5 = 0) :
    ⊢ codeAt a bs -∗ osIs os -∗
      (∀ v L rcx r11, ⌜(SafeJIT.Proc.Sys.isErr v ∧ L = 0) ∨
          (MmapOk v (pageUp (sysArg f 1).toNat) ∧ L = pageUp (sysArg f 1).toNat)⌝ -∗
        bytesAt v (Perm.ofProt (sysArg f 2)) (List.replicate L 0) -∗ osIs os -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      (sysArg f 0 = 0 ∧ 0 < (sysArg f 1).toNat ∧
        (sysArg f 3).toNat = SafeJIT.Proc.Sys.MAP_PRIVATE_ANON ∧ sysArg f 4 = -1 ∧
        sysArg f 5 = 0 ∧
      ((∃ v, SafeJIT.Proc.Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ base : Addr,
        SafeJIT.Proc.Sys.pageAligned base ∧
        base.toNat + pageUp (sysArg f 1).toNat ≤ Sys.userTop ∧
        μ.free base (pageUp (sysArg f 1).toNat) ∧
        o = .ret base (μ.mapZero base (pageUp (sysArg f 1).toNat) (Perm.ofProt (sysArg f 2))) os)) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  have hnx : ∀ μ os' c, ¬ sysStep (f.gpr 0) (sysArg f) μ os' (.exit c) := by
    intro μ os' c h
    rw [hnr] at h; unfold sysStep at h
    repeat rw [if_neg (by decide)] at h
    rw [if_pos (by decide)] at h
    obtain ⟨-, -, -, -, -, ⟨_, -, h⟩ | ⟨_, -, -, -, h⟩⟩ := h <;> cases h
  iintro #Hc Hos K
  iapply (wp_syscall_ret [⟨a, .discard, ⟨true, false, true⟩, bs⟩]
    (fun μ os hk => hS μ os (code_chunk hk)) htf hnx) $$ [Hc]
  · simp only [chunks]; isplitl []
    · iexact Hc
    · iempintro
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, (hst μ _).2 ⟨ha, hlen, hfl, hfd, hof, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2.2.2.2 with ⟨v', he, ho⟩ | ⟨base, hal, htop, hfree, ho⟩ <;> cases ho
  · imodintro
    iexists h
    iframe Hauth Hos0
    isplitr
    · ipureintro; exact hok
    · iintro %rcx %r11
      have hv : (SafeJIT.Proc.Sys.isErr v ∧ 0 = 0) ∨
          (MmapOk v (pageUp (sysArg f 1).toNat) ∧ 0 = pageUp (sysArg f 1).toNat) := .inl ⟨he, rfl⟩
      iapply K $$ %v %0 %rcx %r11 %hv
      · simp only [List.replicate, bytesQ_nil]; iempintro
      · iexact Hos
  · have hL : pageUp (sysArg f 1).toNat < 2 ^ 64 := by
      simp only [Sys.userTop, pageSize] at htop; omega
    imod (bytes_alloc (Perm.ofProt (sysArg f 2)) (pageUp (sysArg f 1).toNat) v (fun x hx => by
        cases hc : get? h x with
        | none => rfl
        | some c =>
          have := hok.sub _ _ hc; rw [Mem.mem_free_none hfree hx] at this; cases this)
      hL) $$ Hauth with ⟨%h', Hauth, Hb, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth Hos0
    isplitr
    · ipureintro
      refine ⟨fun x c hx => ?_, fun x c hx => ?_⟩
      · rw [hh'] at hx
        simp only [Mem.mapZero_apply]
        split at hx
        · rename_i hr; rw [if_pos hr]; exact hx
        · have hs := hok.sub _ _ hx
          rw [if_neg]; · exact hs
          intro hr'; rw [Mem.mem_free_none hfree hr'] at hs; cases hs
      · rw [hh'] at hx
        split at hx
        · rename_i hr
          obtain ⟨i, hi, rfl⟩ := (inRange_iff (by omega)).1 hr
          simp only [UserAddr, Sys.userTop, SafeJIT.Proc.Sys.userTop, pageSize] at htop hi ⊢
          have : (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
            simp [BitVec.toNat_add]; omega
          rw [this]; omega
        · exact hok.user _ _ hx
    · iintro %rcx %r11
      have hv : (SafeJIT.Proc.Sys.isErr v ∧ pageUp (sysArg f 1).toNat = 0) ∨
          (MmapOk v (pageUp (sysArg f 1).toNat) ∧
            pageUp (sysArg f 1).toNat = pageUp (sysArg f 1).toNat) := .inr ⟨⟨hal, htop⟩, rfl⟩
      iapply K $$ %v %_ %rcx %r11 %hv Hb Hos

end SafeJIT.X86.Sep
