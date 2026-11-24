/-
Syscall rules for the x86 separation logic.

The neutral ghost-state lemmas (`bytes_alloc`, `bytes_free`, `osIs_agree`) and
the outcome predicates (`WriteRes`, `ReadRes`, …) are shared with RV64
(`SafeJIT.Sep.Bytes`, `SafeJIT.Sep.Model.Sys`).  x86's `mmap` contract already
keeps the whole mapping below `Sys.userTop`, so unlike RV64 the proof owns all
of it.  The other rules mirror RV64's (`SafeJIT.Sep.Sys`): at a `syscall` in the
code `codeAt a bs` (`hS`), with the arguments `sysArg f` and RCX/R11 clobbered.
x86 has no `riscv_flush_icache`, and no clean-address bookkeeping.
-/
import SafeJIT.X86.Sep.Rules
import SafeJIT.X86.Sep.SysLemmas

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr Byte Mem OS Cell Perm pageSize)
open SafeJIT.X86
open SafeJIT.Proc (Fd)
open SafeJIT.Proc.Sys (isErr pageAligned updFd AT_FDCWD O_RDONLY SEEK_SET SEEK_CUR SEEK_END)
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

/-! ## Generic rules -/

/-- `wp_syscall_ret` at a `syscall` in the code `codeAt a bs`. -/
theorem wp_sys_ret {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnx : ¬ ((f.gpr 0).toNat = Sys.nr_exit_group ∨ (f.gpr 0).toNat = Sys.nr_exit)) :
    ⊢ codeAt a bs -∗
      (∀ h μ os, (G.γm ↪●MAP h) -∗ ⌜MemOK h μ⌝ -∗ (G.γo ↪VAR{.own (1 : Qp).half} os) ==∗
        ⌜∃ o, sysStep (f.gpr 0) (sysArg f) μ os o⌝ ∗
        ∀ r μ' os', ⌜sysStep (f.gpr 0) (sysArg f) μ os (.ret r μ' os')⌝ ==∗
          ∃ h', (G.γm ↪●MAP h') ∗ ⌜MemOK h' μ'⌝ ∗ (G.γo ↪VAR{.own (1 : Qp).half} os') ∗
            ∀ rcx r11, WP (AExpr.run ((f.set .GPR (sysRetGprs f r rcx r11)).set .RIP (f .RIP + 2)))
              @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc H
  iapply (wp_syscall_ret [⟨a, .discard, ⟨true, false, true⟩, bs⟩]
    (fun μ os hk => hS μ os (code_chunk hk)) htf (fun _ _ _ h => hnx (sysStep_exit h))) $$ [Hc] H
  simp only [chunks]; isplitl []
  · iexact Hc
  · iempintro

/-- A returning syscall that leaves memory alone.  `R` is the memory the call
reads; `Mh` what it needs to know about it. -/
theorem wp_sys_os {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {R : IP} (Mh : MemF Cell → Prop) (Post : BitVec 64 → OS → Prop)
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnx : ¬ ((f.gpr 0).toNat = Sys.nr_exit_group ∨ (f.gpr 0).toNat = Sys.nr_exit))
    (hR : ∀ h, ⊢ (G.γm ↪●MAP h) -∗ R -∗ ⌜Mh h⌝)
    (hprog : ∀ h μ, MemOK h μ → Mh h → ∃ o, sysStep (f.gpr 0) (sysArg f) μ os o)
    (hpost : ∀ h μ v μ' os', MemOK h μ → Mh h → sysStep (f.gpr 0) (sysArg f) μ os (.ret v μ' os') →
      μ' = μ ∧ Post v os') :
    ⊢ codeAt a bs -∗ osIs os -∗ R -∗
      (∀ v os' rcx r11, ⌜Post v os'⌝ -∗ osIs os' -∗ R -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hos HR K
  iapply (wp_sys_ret hS htf hnx) $$ Hc
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hm := hR h $$ Hauth HR
  imodintro
  isplitr
  · ipureintro; exact hprog h μ hok hm
  iintro %v %μ' %os' %hs
  obtain ⟨rfl, hp⟩ := hpost h μ v μ' os' hok hm hs
  simp only [osIs]
  imod ghost_var_update_halves os' $$ Hos0 Hos with ⟨Hos0, Hos⟩
  imodintro
  iexists h
  iframe Hauth Hos0
  isplitr
  · ipureintro; exact hok
  · iintro %rcx %r11
    iapply K $$ %v %os' %rcx %r11 %hp Hos HR

/-- `wp_sys_os` for a call that reads no memory. -/
theorem wp_sys_os0 {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    (Post : BitVec 64 → OS → Prop)
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnx : ¬ ((f.gpr 0).toNat = Sys.nr_exit_group ∨ (f.gpr 0).toNat = Sys.nr_exit))
    (hprog : ∀ μ, ∃ o, sysStep (f.gpr 0) (sysArg f) μ os o)
    (hpost : ∀ μ v μ' os', sysStep (f.gpr 0) (sysArg f) μ os (.ret v μ' os') → μ' = μ ∧ Post v os') :
    ⊢ codeAt a bs -∗ osIs os -∗
      (∀ v os' rcx r11, ⌜Post v os'⌝ -∗ osIs os' -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hos K
  ihave H := wp_sys_os (R := iprop(⌜True⌝)) (fun _ => True) Post hS htf hnx
    (fun h => by iintro _ _; ipureintro; trivial) (fun h μ _ _ => hprog μ)
    (fun h μ v μ' os' _ _ hs => hpost μ v μ' os' hs) $$ Hc Hos
  iapply H
  · ipureintro; trivial
  iintro %v %os' %rcx %r11 %hp Hos _
  iapply K $$ %v %os' %rcx %r11 %hp Hos

/-! ## `write` -/

/-- **`write(fd, d, len)`** of the bytes `ds` to the output stream `s`. -/
theorem wp_sys_write {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {s : Nat} {dq : DFrac} {p : Perm} {ds : List Byte} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 1#64) (hd : sysArg f 1 = d) (hfd : os.fds (sysArg f 0).toNat = some (.out s))
    (hlen : ds.length = (sysArg f 2).toNat) (hpr : p.r = true) :
    ⊢ codeAt a bs -∗ osIs os -∗ bytesQ d dq p ds -∗
      (∀ v os' rcx r11, ⌜WriteRes os s ds v os'⌝ -∗ osIs os' -∗ bytesQ d dq p ds -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      ((∃ s, os.fds (sysArg f 0).toNat = some (.out s)) ∧ μ.readable (sysArg f 1) (sysArg f 2).toNat ∧
        ((∃ v, isErr v ∧ o = .ret v μ os) ∨ ∃ (k : Nat) (bs : List Byte),
          (k ≤ (sysArg f 2).toNat ∧ (0 < k ∨ (sysArg f 2).toNat = 0)) ∧
          μ.loadList (sysArg f 1) k = some bs ∧
          ∃ s, os.fds (sysArg f 0).toNat = some (.out s) ∧
            o = .ret (BitVec.ofNat 64 k) μ { os with out := os.out ++ [(s, bs)] })) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  refine wp_sys_os (HasB · (sysArg f 1) p ds) (WriteRes os s ds) hS htf (by rw [hnr]; decide)
    (fun h => SafeJIT.Sep.bytesQ_lookup ds _) (fun h μ hok hh => ?_) (fun h μ v μ' os' hok hh ho => ?_)
  · have hw := HasB.noWrap hh hok
    refine ⟨_, (hst μ _).2 ⟨⟨s, hfd⟩, ?_, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
    rw [← hlen]; exact HasB.can hh hok hw _ hpr
  · obtain ⟨-, -, ho⟩ := (hst μ _).1 ho
    rcases ho with ⟨v', he, ho⟩ | ⟨k, bs', ⟨hk, hk0⟩, hl, s', hs', ho⟩
    · cases ho; exact ⟨rfl, .inl ⟨he, rfl⟩⟩
    · cases ho
      rw [hfd] at hs'; cases hs'
      have hl' := HasB.loadList hok (hh.take k)
      rw [List.length_take, Nat.min_eq_left (by omega), hl] at hl'
      cases hl'
      exact ⟨rfl, .inr ⟨k, by omega, by omega, rfl, rfl⟩⟩

/-! ## `close` and `lseek` -/

theorem wp_sys_close {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 3#64) :
    ⊢ codeAt a bs -∗ osIs os -∗
      (∀ v os' rcx r11, ⌜CloseRes os (sysArg f 0).toNat v os'⌝ -∗ osIs os' -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨
        o = .ret 0 μ { os with fds := updFd os.fds (sysArg f 0).toNat none }) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  refine wp_sys_os0 _ hS htf (by rw [hnr]; decide) (fun μ => ⟨_, (hst μ _).2 (.inr rfl)⟩)
    (fun μ v μ' os' ho => ?_)
  rcases (hst μ _).1 ho with ⟨v', he, ho⟩ | ho <;> cases ho
  · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

theorem wp_sys_lseek {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {cs : List Byte} {off : Nat}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 8#64) (hfd : os.fds (sysArg f 0).toNat = some (.file cs off)) :
    ⊢ codeAt a bs -∗ osIs os -∗
      (∀ v os' rcx r11, ⌜LseekRes os (sysArg f 0).toNat (sysArg f 2).toNat (sysArg f 1) v os'⌝ -∗
        osIs os' -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      ((∃ cs off, os.fds (sysArg f 0).toNat = some (.file cs off)) ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨ ∃ cs off, os.fds (sysArg f 0).toNat = some (.file cs off) ∧
        ∃ base : Int,
          ((sysArg f 2).toNat = SEEK_SET ∧ base = 0 ∨ (sysArg f 2).toNat = SEEK_CUR ∧ base = off ∨
           (sysArg f 2).toNat = SEEK_END ∧ base = cs.length) ∧
          0 ≤ base + (sysArg f 1).toInt ∧
          o = .ret (BitVec.ofInt 64 (base + (sysArg f 1).toInt)) μ
            { os with
              fds := updFd os.fds (sysArg f 0).toNat
                (some (.file cs (base + (sysArg f 1).toInt).toNat)) })) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  refine wp_sys_os0 _ hS htf (by rw [hnr]; decide)
    (fun μ => ⟨_, (hst μ _).2 ⟨⟨cs, off, hfd⟩, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩)
    (fun μ v μ' os' ho => ?_)
  rcases ((hst μ _).1 ho).2 with ⟨v', he, ho⟩ | ⟨cs', off', hf', base, hb, h0, ho⟩ <;> cases ho
  · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨cs', off', hf', base, hb, h0, rfl, rfl⟩⟩

/-! ## `openat` -/

theorem wp_sys_openat {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {dq : DFrac} {p : Perm} {s : List Byte} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 257#64) (hd : sysArg f 1 = d) (hat : sysArg f 0 = AT_FDCWD)
    (hfl : (sysArg f 2).toNat = O_RDONLY) (hp : p.r = true) :
    ⊢ codeAt a bs -∗ osIs os -∗ cstrQ d dq p s -∗
      (∀ v os' rcx r11, ⌜OpenRes os s v os'⌝ -∗ osIs os' -∗ cstrQ d dq p s -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      (sysArg f 0 = AT_FDCWD ∧ (sysArg f 2).toNat = O_RDONLY ∧ (∃ p, μ.cstring (sysArg f 1) p) ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨ ∃ p cs fd, μ.cstring (sysArg f 1) p ∧ os.fs p = some cs ∧
        os.fds fd = none ∧ fd < 2 ^ 31 ∧
        o = .ret (BitVec.ofNat 64 fd) μ { os with fds := updFd os.fds fd (some (.file cs 0)) })) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  refine wp_sys_os (fun h => 0 ∉ s ∧ HasB h (sysArg f 1) p (s ++ [0])) (OpenRes os s) hS htf
    (by rw [hnr]; decide) (fun h => ?_) (fun h μ hok ⟨h0, hh⟩ => ?_)
    (fun h μ v μ' os' hok ⟨h0, hh⟩ ho => ?_)
  · simp only [cstrQ]
    iintro Hauth ⟨%h0, Hb⟩
    ihave %hh := SafeJIT.Sep.bytesQ_lookup _ _ $$ Hauth Hb
    ipureintro; exact ⟨h0, hh⟩
  · exact ⟨_, (hst μ _).2 ⟨hat, hfl, ⟨s, HasB.cstring hh hok h0 hp⟩, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  · rcases ((hst μ _).1 ho).2.2.2 with ⟨v', he, ho⟩ | ⟨s', cs, fd, hs', hfs, hfd, hlt, ho⟩ <;>
      cases ho
    · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
    · have hc := HasB.cstring hh hok h0 hp
      obtain rfl := cstr_uniq s' s _ hs'.2.2 h0 hs'.2.1 hc.2.1
      exact ⟨rfl, .inr ⟨cs, fd, hfs, hfd, hlt, rfl, rfl⟩⟩

/-! ## `read` -/

/-- **`read(fd, d, len)`** into the owned bytes `ds`: `data` is what was read. -/
theorem wp_sys_read {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {fd : Fd} {p : Perm} {ds : List Byte} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 0#64) (hd : sysArg f 1 = d) (hfd : os.fds (sysArg f 0).toNat = some fd)
    (hf1 : fd ≠ .out 1) (hf2 : fd ≠ .out 2) (hlen : ds.length = (sysArg f 2).toNat)
    (hpw : p.w = true) :
    ⊢ codeAt a bs -∗ osIs os -∗ bytesAt d p ds -∗
      (∀ v data os' rcx r11, ⌜ReadRes os (sysArg f 0).toNat (sysArg f 2).toNat v data os'⌝ -∗
        osIs os' -∗ bytesAt d p (data ++ ds.drop data.length) -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      ((∃ f', os.fds (sysArg f 0).toNat = some f' ∧ f' ≠ .out 1 ∧ f' ≠ .out 2) ∧
        μ.writable (sysArg f 1) (sysArg f 2).toNat ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨
        (os.fds (sysArg f 0).toNat = some .input ∧ ∃ bs : List Byte, bs.length ≤ (sysArg f 2).toNat ∧
          o = .ret (BitVec.ofNat 64 bs.length) (μ.storeList (sysArg f 1) bs) os) ∨
        (∃ cs off, os.fds (sysArg f 0).toNat = some (.file cs off) ∧
          ∃ k, k ≤ (sysArg f 2).toNat ∧ k ≤ cs.length - off ∧
            (0 < k ∨ (sysArg f 2).toNat = 0 ∨ cs.length ≤ off) ∧
            o = .ret (BitVec.ofNat 64 k) (μ.storeList (sysArg f 1) ((cs.drop off).take k))
              { os with fds := updFd os.fds (sysArg f 0).toNat (some (.file cs (off + k))) }))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  iintro #Hc Hos Hb K
  iapply (wp_sys_ret hS htf (by rw [hnr]; decide)) $$ Hc
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := SafeJIT.Sep.bytesQ_lookup _ _ $$ Hauth Hb
  have hw : μ.writable (sysArg f 1) (sysArg f 2).toNat := by
    rw [← hlen]; exact HasB.can hh hok (HasB.noWrap hh hok) _ hpw
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨⟨fd, hfd, hf1, hf2⟩, hw, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  obtain ⟨data, hres, rfl⟩ : ∃ data, ReadRes os0 (sysArg f 0).toNat (sysArg f 2).toNat v data os' ∧
      μ' = μ.storeList (sysArg f 1) data := by
    rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨hin, d, hd, ho⟩ |
        ⟨cs, off, hcs, k, hk, hk', hk0, ho⟩ <;> cases ho
    · exact ⟨[], .inl ⟨he, rfl, rfl⟩, (Mem.storeList_nil _ _).symm⟩
    · exact ⟨d, .inr (.inl ⟨hin, hd, rfl, rfl⟩), rfl⟩
    · exact ⟨_, .inr (.inr ⟨cs, off, hcs, k, hk, hk', hk0, rfl, rfl, rfl⟩), rfl⟩
  have hdl := hres.len
  simp only [osIs]
  imod ghost_var_update_halves os' $$ Hos0 Hos with ⟨Hos0, Hos⟩
  imod (SafeJIT.Sep.bytesQ_update (p' := p) ds (data ++ ds.drop data.length) (sysArg f 1) (by simp; omega)
    (by have := HasB.noWrap hh hok; have := (sysArg f 1).isLt; omega)) $$ Hauth Hb
    with ⟨%h', Hauth, Hb, %hh'⟩
  imodintro
  iexists h'
  iframe Hauth Hos0
  isplitr
  · ipureintro; exact memOK_storeList hok hh (by omega) hh'
  · iintro %rcx %r11
    iapply K $$ %v %data %os' %rcx %r11 %hres Hos Hb

/-! ## `clock_gettime` -/

/-- **`clock_gettime(clk, d)`**: any 16 bytes at `d`. -/
theorem wp_sys_clock_gettime {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP}
    {os : OS} {p : Perm} {w : BitVec (8 * 16)} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 228#64) (hd : sysArg f 1 = d) (hpw : p.w = true) :
    ⊢ codeAt a bs -∗ osIs os -∗ ptsN d (.own 1) p 16 w -∗
      (∀ v w' rcx r11, ⌜isErr v ∨ v = 0⌝ -∗ osIs os -∗ ptsN d (.own 1) p 16 w' -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      (μ.writable (sysArg f 1) 16 ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨
        ∃ w : BitVec 128, o = .ret 0 (μ.store (sysArg f 1) 16 w) os)) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  iintro #Hc Hos Hb K
  iapply (wp_sys_ret hS htf (by rw [hnr]; decide)) $$ Hc
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := ptsN_lookup 16 _ _ (by decide) $$ Hauth Hb
  have hw : μ.writable (sysArg f 1) 16 := by
    refine ⟨?_, fun i hi => ⟨_, hok.sub _ _ (hh.at (by decide) hi), hpw⟩⟩
    have hu := hok.user _ _ (hh.at (i := 0) (by decide) (by decide))
    simp only [UserAddr, SafeJIT.Proc.Sys.userTop, BitVec.toNat_add, BitVec.toNat_ofNat] at hu
    omega
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hw, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2 with ⟨v', he, ho⟩ | ⟨w', ho⟩ <;> cases ho
  · imodintro
    iexists h
    iframe Hauth Hos0
    isplitr
    · ipureintro; exact hok
    · iintro %rcx %r11
      have hv : isErr v ∨ v = 0 := .inl he
      iapply K $$ %v %w %rcx %r11 %hv Hos Hb
  · imod (ptsN_update 16 (sysArg f 1) w w' (by decide)) $$ Hauth Hb with ⟨%h', Hauth, Hb, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth Hos0
    isplitr
    · ipureintro; exact memOK_store hok hh hh'
    · iintro %rcx %r11
      have hv : isErr (0 : BitVec 64) ∨ (0 : BitVec 64) = 0 := .inr rfl
      iapply K $$ %0 %w' %rcx %r11 %hv Hos Hb

/-! ## `munmap` and `mprotect` -/

/-- **`munmap(d, len)`** of the owned whole pages `ds`. -/
theorem wp_sys_munmap {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP} {os : OS}
    {p : Perm} {ds : List Byte} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 11#64) (hd : sysArg f 0 = d) (hal : pageAligned (sysArg f 0))
    (hlen : ds.length = (sysArg f 1).toNat) (hpg : ds.length % pageSize = 0) :
    ⊢ codeAt a bs -∗ osIs os -∗ bytesAt d p ds -∗
      (∀ v ds' rcx r11, ⌜(isErr v ∧ ds' = ds) ∨ (v = 0 ∧ ds' = [])⌝ -∗
        bytesAt d p ds' -∗ osIs os -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      (pageAligned (sysArg f 0) ∧ μ.mapped (sysArg f 0) (sysArg f 1).toNat ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨
        ((11#64 : BitVec 64).toNat = Sys.nr_mprotect ∧
          o = .ret 0 (μ.protect (sysArg f 0) (pageUp (sysArg f 1).toNat)
            (Perm.ofProt (sysArg f 2))) os) ∨
        ((11#64 : BitVec 64).toNat = Sys.nr_munmap ∧
          o = .ret 0 (μ.unmap (sysArg f 0) (pageUp (sysArg f 1).toNat)) os))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  iintro #Hc Hos Hb K
  iapply (wp_sys_ret hS htf (by rw [hnr]; decide)) $$ Hc
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := SafeJIT.Sep.bytesQ_lookup _ _ $$ Hauth Hb
  have hm : μ.mapped (sysArg f 0) (sysArg f 1).toNat := by
    rw [← hlen]; exact HasB.can hh hok (HasB.noWrap hh hok) _ rfl
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hal, hm, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨hc, -⟩ | ⟨-, ho⟩
  · cases ho
    imodintro
    iexists h
    iframe Hauth Hos0
    isplitr
    · ipureintro; exact hok
    · iintro %rcx %r11
      have hv : (isErr v ∧ ds = ds) ∨ (v = 0 ∧ ds = []) := .inl ⟨he, rfl⟩
      iapply K $$ %v %ds %rcx %r11 %hv Hb Hos
  · exact absurd hc (by decide)
  · cases ho
    rw [← hlen, pageUp_of_aligned hpg]
    have hbl := HasB.below hh hok
    imod (bytes_free ds (sysArg f 0) (by omega)) $$ Hauth Hb with ⟨%h', Hauth, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth Hos0
    isplitr
    · ipureintro
      refine ⟨fun x c hx => ?_, fun x c hx => ?_⟩
      · rw [hh'] at hx
        simp only [Mem.unmap_apply]
        split at hx
        · cases hx
        · rename_i hr; rw [if_neg hr]; exact hok.sub _ _ hx
      · rw [hh'] at hx
        split at hx
        · cases hx
        · exact hok.user _ _ hx
    · iintro %rcx %r11
      have hv : (isErr (0 : BitVec 64) ∧ ([] : List Byte) = ds) ∨
          ((0 : BitVec 64) = 0 ∧ ([] : List Byte) = []) := .inr ⟨rfl, rfl⟩
      iapply K $$ %0 %([] : List Byte) %rcx %r11 %hv
      · simp only [bytesQ_nil]; iempintro
      · iexact Hos

/-- **`mprotect(d, len, prot)`** of the owned whole pages `ds`. -/
theorem wp_sys_mprotect {E : CoPset} {f : Regs} {a : Addr} {bs : List Byte} {Φ : Byte → IP}
    {os : OS} {p : Perm} {ds : List Byte} {d : Addr}
    (hS : ∀ μ os, (codeSeg a bs).loaded μ → atSyscall ⟨f, μ, os⟩) (htf : f .TF = 0)
    (hnr : f.gpr 0 = 10#64) (hd : sysArg f 0 = d) (hal : pageAligned (sysArg f 0))
    (hlen : ds.length = (sysArg f 1).toNat) (hpg : ds.length % pageSize = 0) :
    ⊢ codeAt a bs -∗ osIs os -∗ bytesAt d p ds -∗
      (∀ v p' rcx r11, ⌜(isErr v ∧ p' = p) ∨ (v = 0 ∧ p' = Perm.ofProt (sysArg f 2))⌝ -∗
        bytesAt d p' ds -∗ osIs os -∗
        WP (AExpr.run ((f.set .GPR (sysRetGprs f v rcx r11)).set .RIP (f .RIP + 2)))
          @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst hd
  have hst : ∀ μ o, sysStep (f.gpr 0) (sysArg f) μ os o ↔
      (pageAligned (sysArg f 0) ∧ μ.mapped (sysArg f 0) (sysArg f 1).toNat ∧
      ((∃ v, isErr v ∧ o = .ret v μ os) ∨
        ((10#64 : BitVec 64).toNat = Sys.nr_mprotect ∧
          o = .ret 0 (μ.protect (sysArg f 0) (pageUp (sysArg f 1).toNat)
            (Perm.ofProt (sysArg f 2))) os) ∨
        ((10#64 : BitVec 64).toNat = Sys.nr_munmap ∧
          o = .ret 0 (μ.unmap (sysArg f 0) (pageUp (sysArg f 1).toNat)) os))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; try rfl
  iintro #Hc Hos Hb K
  iapply (wp_sys_ret hS htf (by rw [hnr]; decide)) $$ Hc
  iintro %h %μ %os0 Hauth %hok Hos0
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := SafeJIT.Sep.bytesQ_lookup _ _ $$ Hauth Hb
  have hw := HasB.noWrap hh hok
  have hm : μ.mapped (sysArg f 0) (sysArg f 1).toNat := by
    rw [← hlen]; exact HasB.can hh hok hw _ rfl
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hal, hm, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨-, ho⟩ | ⟨hc, -⟩
  · cases ho
    imodintro
    iexists h
    iframe Hauth Hos0
    isplitr
    · ipureintro; exact hok
    · iintro %rcx %r11
      have hv : (isErr v ∧ p = p) ∨ (v = 0 ∧ p = Perm.ofProt (sysArg f 2)) := .inl ⟨he, rfl⟩
      iapply K $$ %v %p %rcx %r11 %hv Hb Hos
  · cases ho
    rw [← hlen, pageUp_of_aligned hpg]
    imod (SafeJIT.Sep.bytesQ_update (p' := Perm.ofProt (sysArg f 2)) ds ds (sysArg f 0) rfl
      (by have := (sysArg f 0).isLt; omega)) $$ Hauth Hb with ⟨%h', Hauth, Hb, %hh'⟩
    imodintro
    iexists h'
    iframe Hauth Hos0
    isplitr
    · ipureintro
      refine ⟨fun x c hx => ?_, fun x c hx => ?_⟩
      · rw [hh'] at hx
        simp only [Mem.protect_apply]
        split at hx
        · rename_i hr
          rw [if_pos hr]
          obtain ⟨i, hi, rfl⟩ := (inRange_iff (by omega)).1 hr
          rw [hok.sub _ _ (hh i hi)]
          rw [Mem.sub_add_ofNat _ (by omega)] at hx
          simp only [Option.some.injEq] at hx; subst hx
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        · rename_i hr; rw [if_neg hr]; exact hok.sub _ _ hx
      · rw [hh'] at hx
        split at hx
        · rename_i hr
          obtain ⟨i, hi, rfl⟩ := (inRange_iff (by omega)).1 hr
          exact HasB.user hh hok hi
        · exact hok.user _ _ hx
    · iintro %rcx %r11
      have hv : (isErr (0 : BitVec 64) ∧ Perm.ofProt (sysArg f 2) = p) ∨
          ((0 : BitVec 64) = 0 ∧ Perm.ofProt (sysArg f 2) = Perm.ofProt (sysArg f 2)) := .inr ⟨rfl, rfl⟩
      iapply K $$ %0 %(Perm.ofProt (sysArg f 2)) %rcx %r11 %hv Hb Hos
  · exact absurd hc (by decide)

end SafeJIT.X86.Sep
