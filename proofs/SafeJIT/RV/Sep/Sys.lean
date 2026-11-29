/-
System calls in the separation logic.

`wp_ecall_ret` is the generic rule for an `ecall` that returns: the caller
inspects the authoritative memory and kernel state, shows that the call can
proceed, and re-establishes the state interpretation for every return
outcome.  `wp_ecall_exit` is the rule for `exit`/`exit_group`.  The specific
rules (`write`, `mmap`, …) are derived from these.
-/
import SafeJIT.Sep.Bytes
import SafeJIT.RV.Sep.Rules
import SafeJIT.Sep.Model.Sys

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Pure facts about owned byte ranges -/

theorem HasB.loadList {h : MemF Cell} {μ : Mem} {p : Perm} (hok : MemOK h μ) :
    ∀ {bs : List Byte} {a : Addr}, HasB h a p bs → μ.loadList a bs.length = some bs
  | [], _, _ => rfl
  | b :: bs, a, hh => by
    have h0 := hok.sub _ _ (by simpa using hh 0 (by simp))
    have h1 : HasB h (a + 1) p bs := fun i hi => by
      have := hh (i + 1) (by simp; omega)
      rw [add_one_ofNat]; simpa using this
    simp only [List.length_cons, Mem.loadList, h0, HasB.loadList hok h1]
    rfl

theorem HasB.user {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) {i : Nat} (hi : i < bs.length) :
    UserAddr (a + BitVec.ofNat 64 i) := hok.user _ _ (hh i hi)

theorem HasB.can {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) (hlen : a.toNat + bs.length ≤ 2 ^ 64) (q : Perm → Bool)
    (hq : q p = true) : μ.can q a bs.length :=
  ⟨hlen, fun i hi => ⟨_, hok.sub _ _ (hh i hi), hq⟩⟩

variable [G : EngineGS]

/-! ## Clean addresses and owned bytes -/

/-! ## Generic rules -/

/-- The arguments of a syscall. -/
def sysArgs (r : ARegs) : Nat → BitVec 64 :=
  args6 (r.x 10) (r.x 11) (r.x 12) (r.x 13) (r.x 14) (r.x 15)

omit G in
theorem sysArgA_st (r : ARegs) (m : AMem) : sysArgA (r.st m) = sysArgs r :=
  sysArgA_eq _

omit G in
theorem fetch_ecall_ne {μ : Mem} {pc : Addr} {i : Instr} (h1 : Fetch μ pc ecallInsn)
    (h2 : Fetch μ pc i.encode) : False :=
  i.encode_ne_ecall (Option.some.inj (h2.2.2.symm.trans h1.2.2))

/-- **A returning syscall**, with the kernel-state part of the state
interpretation (`osI`, which bounds the standard output). -/
theorem wp_ecall_retI {E : CoPset} {r : ARegs} {Φ : Byte → IP} (htx : TextPC r.pc)
    (hnx : ¬ ((r.x 17).toNat = Sys.nr_exit_group ∨ (r.x 17).toNat = Sys.nr_exit)) :
    ⊢ instrAt r.pc ecallInsn -∗
      (∀ h μ os ok, (G.γm ↪●MAP h) -∗ ⌜MemOK h μ⌝ -∗ osI os ok -∗ cleanI h μ ==∗
        ⌜∃ o, sysStep (r.x 17) (sysArgs r) μ os o⌝ ∗
        ∀ v μ' os', ⌜sysStep (r.x 17) (sysArgs r) μ os (.ret v μ' os')⌝ ==∗
          ∃ h', (G.γm ↪●MAP h') ∗ ⌜MemOK h' μ'⌝ ∗ osI os' ok ∗
            cleanI h' μ' ∗ WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hf := instrAt_fetch htx hok $$ Hauth Hcl Hi
  imod H $$ %h %m.mem %m.os %m.ok Hauth %hok Hos Hcl with ⟨%hprog, H⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    obtain ⟨o, ho⟩ := hprog
    rw [← sysArgA_st r m] at ho
    cases o with
    | exit c => exact absurd (sysStep_exit ho) hnx
    | ret v μ os => exact ⟨_, _, AStep.sysRet v μ os hf ho⟩
  iintro !> %e' %m' %hs
  cases hs with
  | insn i fl hf' _ _ => exact (fetch_ecall_ne hf hf').elim
  | sysExit c _ ho => exact absurd (sysStep_exit ho) hnx
  | sysRet v μ' os' _ ho =>
    rw [sysArgA_st] at ho
    imod H $$ %v %μ' %os' %ho with ⟨%h', Hauth, %hok', Hos, Hcl, Hwp⟩
    imod Hclose with -
    imodintro
    isplitl [Hauth Hos Hcl]
    · iexists h'
      iframe Hauth Hos Hcl
      ipureintro; exact hok'
    · iexact Hwp

/-- **A returning syscall** other than `write`: it leaves the output alone. -/
theorem wp_ecall_ret {E : CoPset} {r : ARegs} {Φ : Byte → IP} (htx : TextPC r.pc)
    (hnx : ¬ ((r.x 17).toNat = Sys.nr_exit_group ∨ (r.x 17).toNat = Sys.nr_exit ∨
      (r.x 17).toNat = Sys.nr_write)) :
    ⊢ instrAt r.pc ecallInsn -∗
      (∀ h μ os, (G.γm ↪●MAP h) -∗ ⌜MemOK h μ⌝ -∗ (G.γo ↪VAR{.own (1 : Qp).half} os) -∗
        cleanI h μ ==∗
        ⌜∃ o, sysStep (r.x 17) (sysArgs r) μ os o⌝ ∗
        ∀ v μ' os', ⌜sysStep (r.x 17) (sysArgs r) μ os (.ret v μ' os')⌝ ==∗
          ∃ h', (G.γm ↪●MAP h') ∗ ⌜MemOK h' μ'⌝ ∗ (G.γo ↪VAR{.own (1 : Qp).half} os') ∗
            cleanI h' μ' ∗ WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi H
  iapply wp_ecall_retI htx (fun h => hnx (h.elim .inl (.inr ∘ .inl))) $$ Hi
  iintro %h %μ %os %ok Hauth %hok Hos Hcl
  simp only [osI]
  icases Hos with ⟨Hos, %P, Hb, %hP⟩
  imod H $$ %h %μ %os Hauth %hok Hos Hcl with ⟨%hprog, H⟩
  imodintro
  isplitr
  · ipureintro; exact hprog
  iintro %v %μ' %os' %hs
  have hout := sysStep_out hs fun h => hnx (.inr (.inr h))
  imod H $$ %v %μ' %os' %hs with ⟨%h', Hauth, %hok', Hos, Hcl, Hwp⟩
  imodintro
  iexists h'
  iframe Hauth Hcl Hwp
  isplitr
  · ipureintro; exact hok'
  · iframe Hos
    iexists P
    iframe Hb
    ipureintro
    rw [hout]; exact hP

/-- **`exit`/`exit_group`.** -/
theorem wp_ecall_exit {E : CoPset} {r : ARegs} {Φ : Byte → IP} (htx : TextPC r.pc)
    (hx : (r.x 17).toNat = Sys.nr_exit_group ∨ (r.x 17).toNat = Sys.nr_exit) :
    ⊢ instrAt r.pc ecallInsn -∗ Φ ((r.x 10).setWidth 8) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi HΦ
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hf := instrAt_fetch htx hok $$ Hauth Hcl Hi
  have hst : ∀ o, sysStep (r.x 17) (sysArgA (r.st m)) m.mem m.os o ↔ o = .exit ((r.x 10).setWidth 8) := by
    intro o; rw [sysArgA_st]; unfold sysStep; rw [if_pos hx]; rfl
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact ⟨_, _, AStep.sysExit _ hf ((hst _).2 rfl)⟩
  iintro !> %e' %m' %hs
  cases hs with
  | insn i fl hf' _ _ => exact (fetch_ecall_ne hf hf').elim
  | sysRet v μ' os' _ ho => cases (hst _).1 ho
  | sysExit c _ ho =>
    cases (hst _).1 ho
    imod Hclose with -
    imodintro
    isplitl [Hauth Hos Hcl]
    · iexists h
      iframe Hauth Hos Hcl
      ipureintro; exact hok
    · iapply wp_value' (Expr := AExpr) $$ HΦ

/-! ## Kernel state -/

/-- A syscall that leaves memory alone.  `R` is the memory the call reads; `Mh`
what it needs to know about it. -/
theorem wp_ecall_os {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {R : IP}
    (Mh : MemF Cell → Prop) (Post : BitVec 64 → OS → Prop) (htx : TextPC r.pc)
    (hnx : ¬ ((r.x 17).toNat = Sys.nr_exit_group ∨ (r.x 17).toNat = Sys.nr_exit ∨
      (r.x 17).toNat = Sys.nr_write))
    (hR : ∀ h, ⊢ (G.γm ↪●MAP h) -∗ R -∗ ⌜Mh h⌝)
    (hprog : ∀ h μ, MemOK h μ → Mh h → ∃ o, sysStep (r.x 17) (sysArgs r) μ os o)
    (hpost : ∀ h μ v μ' os', MemOK h μ → Mh h → sysStep (r.x 17) (sysArgs r) μ os (.ret v μ' os') →
      μ' = μ ∧ Post v os') :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ R -∗
      (∀ v os', ⌜Post v os'⌝ -∗ osIs os' -∗ R -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi Hos HR K
  iapply wp_ecall_ret htx hnx $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hm := hR h $$ Hauth HR
  imodintro
  isplitr
  · ipureintro; exact hprog h μ hok hm
  iintro %v %μ' %os' %hs
  obtain ⟨rfl, hp⟩ := hpost h μ v μ' os' hok hm hs
  imod osIs_update os' $$ Hos0 Hos with ⟨Hos0, Hos⟩
  imodintro
  iexists h
  iframe Hauth Hos0 Hcl
  isplitr
  · ipureintro; exact hok
  · iapply K $$ %v %os' %hp Hos HR

/-! ## Owned ranges do not wrap -/

omit G in
theorem HasB.noWrap {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) : a.toNat + bs.length ≤ 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | h0
  · have := a.isLt; omega
  · have ha := (hh.user hok (i := 0) h0).1
    simp only [BitVec.add_zero] at ha
    refine Classical.byContradiction fun hc => ?_
    have hi : Sys.userTop - a.toNat < bs.length := by simp [Sys.userTop] at ha ⊢; omega
    have := (hh.user hok hi).1
    have ht : (a + BitVec.ofNat 64 (Sys.userTop - a.toNat)).toNat = Sys.userTop := by
      simp [BitVec.toNat_add, Sys.userTop] at ha ⊢; omega
    omega

omit G in
theorem HasB.below {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs : List Byte}
    (hh : HasB h a p bs) (hok : MemOK h μ) : bs.length ≤ Sys.userTop := by
  rcases Nat.eq_zero_or_pos bs.length with h0 | h0
  · simp [h0, Sys.userTop]
  · have ha := (hh.user hok (i := 0) h0).1
    simp only [BitVec.add_zero] at ha
    refine Classical.byContradiction fun hc => ?_
    have hi : Sys.userTop - a.toNat < bs.length := by simp [Sys.userTop] at ha hc ⊢; omega
    have := (hh.user hok hi).1
    have ht : (a + BitVec.ofNat 64 (Sys.userTop - a.toNat)).toNat = Sys.userTop := by
      simp [BitVec.toNat_add, Sys.userTop] at ha ⊢; omega
    omega

/-! ## `write` -/

/-- **`write`**, with an output budget: writing to stdout (`s = 1`) needs every
prefix of `bs` to be in the budget `P`, and consumes the written bytes `d`. -/
theorem wp_sys_writeB {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {s : Nat} {dq : DFrac}
    {p : Perm} {bs : List Byte} {a : Addr} {P : List Byte → Prop} (htx : TextPC r.pc)
    (ha : r.x 11 = a) (hnr : r.x 17 = 64#64)
    (hfd : os.fds (r.x 10).toNat = some (.out s)) (hlen : bs.length = (r.x 12).toNat)
    (hpr : p.r = true) (hP : s = 1 → ∀ k ≤ bs.length, 0 < k → P (bs.take k)) :
    ⊢ instrAt r.pc ecallInsn -∗ osB os P -∗ bytesQ a dq p bs -∗
      (∀ v os' d, ⌜WriteRes os s bs v os'⌝ -∗ ⌜stdoutOf os'.out = stdoutOf os.out ++ d⌝ -∗
        osB os' (fun t => P (d ++ t)) -∗ bytesQ a dq p bs -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      ((∃ s, os.fds (r.x 10).toNat = some (.out s)) ∧ μ.readable (r.x 11) (r.x 12).toNat ∧
        ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ (k : Nat) (bs : List Byte),
          (k ≤ (r.x 12).toNat ∧ (0 < k ∨ (r.x 12).toNat = 0)) ∧ μ.loadList (r.x 11) k = some bs ∧
          ∃ s, os.fds (r.x 10).toNat = some (.out s) ∧
            o = .ret (BitVec.ofNat 64 k) μ { os with out := os.out ++ [(s, bs)] })) := by
    intro μ o; rw [hnr]; unfold sysStep; rw [if_neg (by decide), if_pos (by decide)]; rfl
  iintro #Hi Hos Hb K
  iapply wp_ecall_retI htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 %ok Hauth %hok HI Hcl
  ihave %he := osI_agree $$ HI Hos
  subst he
  ihave %hh := bytesQ_lookup bs _ $$ Hauth Hb
  imodintro
  isplitr
  · ipureintro
    have hw := hh.noWrap hok
    refine ⟨_, (hst μ _).2 ⟨⟨s, hfd⟩, ?_, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
    rw [← hlen]; exact hh.can hok hw _ hpr
  iintro %v %μ' %os' %ho
  obtain ⟨rfl, hres⟩ : μ' = μ ∧ WriteRes os0 s bs v os' := by
    obtain ⟨-, -, ho⟩ := (hst μ _).1 ho
    rcases ho with ⟨v', he, ho⟩ | ⟨k, bs', ⟨hk, hk0⟩, hl, s', hs', ho⟩
    · cases ho; exact ⟨rfl, .inl ⟨he, rfl⟩⟩
    · cases ho
      rw [hfd] at hs'; cases hs'
      have hl' := (hh.take k).loadList hok
      rw [List.length_take, Nat.min_eq_left (by omega), hl] at hl'
      cases hl'
      exact ⟨rfl, .inr ⟨k, by omega, by omega, rfl, rfl⟩⟩
  obtain ⟨d, hd, hPd⟩ : ∃ d, stdoutOf os'.out = stdoutOf os0.out ++ d ∧ (d = [] ∨ P d) := by
    rcases hres with ⟨-, rfl⟩ | ⟨k, hk, hk0, -, rfl⟩
    · exact ⟨[], by simp, .inl rfl⟩
    · refine ⟨_, stdoutOf_append _ _ _, ?_⟩
      by_cases hs1 : s = 1
      · rw [if_pos hs1]
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · exact .inl (by simp)
        · exact .inr (hP hs1 k hk hk1)
      · rw [if_neg hs1]; exact .inl rfl
  imod osI_write d hd hPd $$ HI Hos with ⟨HI, Hos⟩
  imodintro
  iexists h
  iframe Hauth HI Hcl
  isplitr
  · ipureintro; exact hok
  · iapply K $$ %v %os' %d %hres %hd Hos Hb

theorem wp_sys_write {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {s : Nat} {dq : DFrac}
    {p : Perm} {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 11 = a) (hnr : r.x 17 = 64#64)
    (hfd : os.fds (r.x 10).toNat = some (.out s)) (hlen : bs.length = (r.x 12).toNat)
    (hpr : p.r = true) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesQ a dq p bs -∗
      (∀ v os', ⌜WriteRes os s bs v os'⌝ -∗ osIs os' -∗ bytesQ a dq p bs -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  simp only [osIs]
  iintro #Hi Hos Hb K
  iapply wp_sys_writeB (P := fun _ => True) htx ha hnr hfd hlen hpr (fun _ _ _ _ => trivial)
    $$ Hi Hos Hb
  iintro %v %os' %d %hres %_ Hos Hb
  iapply K $$ %v %os' %hres Hos Hb

/-- `wp_ecall_os` for a call that reads no memory. -/
theorem wp_ecall_os0 {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS}
    (Post : BitVec 64 → OS → Prop) (htx : TextPC r.pc)
    (hnx : ¬ ((r.x 17).toNat = Sys.nr_exit_group ∨ (r.x 17).toNat = Sys.nr_exit ∨
      (r.x 17).toNat = Sys.nr_write))
    (hprog : ∀ μ, ∃ o, sysStep (r.x 17) (sysArgs r) μ os o)
    (hpost : ∀ μ v μ' os', sysStep (r.x 17) (sysArgs r) μ os (.ret v μ' os') → μ' = μ ∧ Post v os') :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗
      (∀ v os', ⌜Post v os'⌝ -∗ osIs os' -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi Hos K
  ihave H := wp_ecall_os (R := iprop(⌜True⌝)) (fun _ => True) Post htx hnx
    (fun h => by iintro _ _; ipureintro; trivial) (fun h μ _ _ => hprog μ)
    (fun h μ v μ' os' _ _ hs => hpost μ v μ' os' hs) $$ Hi Hos
  iapply H
  · ipureintro; trivial
  iintro %v %os' %hp Hos _
  iapply K $$ %v %os' %hp Hos

/-! ## `close` and `riscv_flush_icache` -/

theorem wp_sys_close {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} (htx : TextPC r.pc)
    (hnr : r.x 17 = 57#64) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗
      (∀ v os', ⌜CloseRes os (r.x 10).toNat v os'⌝ -∗ osIs os' -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨
        o = .ret 0 μ { os with fds := Sys.updFd os.fds (r.x 10).toNat none }) := by
    intro μ o; rw [hnr]; unfold sysStep
    rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
      if_pos (by decide)]; rfl
  refine wp_ecall_os0 _ htx (by rw [hnr]; decide) (fun μ => ⟨_, (hst μ _).2 (.inr rfl)⟩)
    (fun μ v μ' os' ho => ?_)
  rcases (hst μ _).1 ho with ⟨v', he, ho⟩ | ho <;> cases ho
  · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨rfl, rfl⟩⟩

/-- **`riscv_flush_icache`.** On success, the read-only bytes `bs` become
coherent with the instruction cache (and are persisted); on failure they stay
as they were. -/
theorem wp_sys_flush_icache {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {dq : DFrac}
    {p : Perm} {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (hnr : r.x 17 = 259#64)
    (hpw : p.w = false) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesQ a dq p bs -∗
      (∀ v, ((⌜Sys.isErr v⌝ ∗ bytesQ a dq p bs) ∨
          (⌜v = 0⌝ ∗ bytesQ a .discard p bs ∗ cleanN a bs.length)) -∗ osIs os -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ o = .ret 0 μ.flushICache os) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]
  iintro #Hi Hos Hb K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 (.inr rfl)⟩
  iintro %v %μ' %os' %hs
  rcases (hst μ _).1 hs with ⟨v', he, ho⟩ | ho <;> cases ho
  · imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact hok
    · iapply K $$ %v [Hb] Hos
      ileft; iframe Hb; ipureintro; exact he
  · ihave %hh := bytesQ_lookup _ _ $$ Hauth Hb
    imod bytesQ_persist bs a dq $$ Hb with #Hb
    ihave Hcl := cleanI_mono (h' := h) (μ' := μ.flushICache) (fun x c hc _ _ => ⟨hc, rfl⟩) $$ Hcl
    imod cleanI_addB hpw bs a hh (fun _ _ => rfl) $$ Hcl Hb with ⟨Hcl, #Hn⟩
    imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact ⟨hok.sub, hok.user⟩
    · iapply K $$ %0 [] Hos
      iright
      isplitr
      · ipureintro; rfl
      · iframe Hb Hn

/-! ## `lseek` -/

theorem wp_sys_lseek {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {cs : List Byte} {off : Nat}
    (htx : TextPC r.pc) (hnr : r.x 17 = 62#64) (hfd : os.fds (r.x 10).toNat = some (.file cs off)) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗
      (∀ v os', ⌜LseekRes os (r.x 10).toNat (r.x 12).toNat (r.x 11) v os'⌝ -∗ osIs os' -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      ((∃ cs off, os.fds (r.x 10).toNat = some (.file cs off)) ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ cs off, os.fds (r.x 10).toNat = some (.file cs off) ∧
        ∃ base : Int,
          ((r.x 12).toNat = Sys.SEEK_SET ∧ base = 0 ∨ (r.x 12).toNat = Sys.SEEK_CUR ∧ base = off ∨
           (r.x 12).toNat = Sys.SEEK_END ∧ base = cs.length) ∧
          0 ≤ base + (r.x 11).toInt ∧
          o = .ret (BitVec.ofInt 64 (base + (r.x 11).toInt)) μ
            { os with
              fds := Sys.updFd os.fds (r.x 10).toNat (some (.file cs (base + (r.x 11).toInt).toNat)) })) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  refine wp_ecall_os0 _ htx (by rw [hnr]; decide)
    (fun μ => ⟨_, (hst μ _).2 ⟨⟨cs, off, hfd⟩, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩)
    (fun μ v μ' os' ho => ?_)
  rcases ((hst μ _).1 ho).2 with ⟨v', he, ho⟩ | ⟨cs', off', hf', base, hb, h0, ho⟩ <;> cases ho
  · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
  · exact ⟨rfl, .inr ⟨cs', off', hf', base, hb, h0, rfl, rfl⟩⟩

/-! ## `openat` -/

omit G in
theorem cstr_uniq {μ : Mem} : ∀ (s t : List Byte) (a : Addr), 0 ∉ s → 0 ∉ t →
    μ.loadList a (s.length + 1) = some (s ++ [0]) → μ.loadList a (t.length + 1) = some (t ++ [0]) →
    s = t
  | [], [], _, _, _, _, _ => rfl
  | [], b :: t, a, _, ht, h1, h2 => by
    obtain ⟨c, _, hc, -, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', -, he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp at he he'
    exact (ht (he'.1 ▸ he.1 ▸ List.mem_cons_self)).elim
  | b :: s, [], a, hs, _, h1, h2 => by
    obtain ⟨c, _, hc, -, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', -, he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp at he he'
    exact (hs (he.1 ▸ he'.1 ▸ List.mem_cons_self)).elim
  | b :: s, b' :: t, a, hs, ht, h1, h2 => by
    obtain ⟨c, _, hc, hr, he⟩ := loadList_succ h1
    obtain ⟨c', _, hc', hr', he'⟩ := loadList_succ h2
    rw [hc] at hc'; cases hc'
    simp only [List.cons_append, List.cons.injEq] at he he'
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨rfl, rfl⟩ := he'
    rw [cstr_uniq s t (a + 1) (fun h => hs (.tail _ h)) (fun h => ht (.tail _ h))
      (by simpa using hr) (by simpa using hr')]

omit G in
theorem HasB.cstring {h : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {s : List Byte}
    (hh : HasB h a p (s ++ [0])) (hok : MemOK h μ) (h0 : 0 ∉ s) (hp : p.r = true) :
    μ.cstring a s := by
  have hl := hh.loadList hok
  have hc := hh.can hok (hh.noWrap hok) _ hp
  simp only [List.length_append, List.length_singleton] at hl hc
  exact ⟨hc, hl, h0⟩

theorem wp_sys_openat {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {dq : DFrac} {p : Perm}
    {s : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 11 = a) (hnr : r.x 17 = 56#64) (hat : r.x 10 = Sys.AT_FDCWD)
    (hfl : (r.x 12).toNat = Sys.O_RDONLY) (hp : p.r = true) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ cstrQ a dq p s -∗
      (∀ v os', ⌜OpenRes os s v os'⌝ -∗ osIs os' -∗ cstrQ a dq p s -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      (r.x 10 = Sys.AT_FDCWD ∧ (r.x 12).toNat = Sys.O_RDONLY ∧ (∃ p, μ.cstring (r.x 11) p) ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ p cs fd, μ.cstring (r.x 11) p ∧ os.fs p = some cs ∧
        os.fds fd = none ∧ fd < 2 ^ 31 ∧
        o = .ret (BitVec.ofNat 64 fd) μ { os with fds := Sys.updFd os.fds fd (some (.file cs 0)) })) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  refine wp_ecall_os (fun h => 0 ∉ s ∧ HasB h (r.x 11) p (s ++ [0])) (OpenRes os s) htx
    (by rw [hnr]; decide) (fun h => ?_) (fun h μ hok ⟨h0, hh⟩ => ?_)
    (fun h μ v μ' os' hok ⟨h0, hh⟩ ho => ?_)
  · simp only [cstrQ]
    iintro Hauth ⟨%h0, Hb⟩
    ihave %hh := bytesQ_lookup _ _ $$ Hauth Hb
    ipureintro; exact ⟨h0, hh⟩
  · exact ⟨_, (hst μ _).2 ⟨hat, hfl, ⟨s, hh.cstring hok h0 hp⟩, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  · rcases ((hst μ _).1 ho).2.2.2 with ⟨v', he, ho⟩ | ⟨s', cs, fd, hs', hfs, hfd, hlt, ho⟩ <;>
      cases ho
    · exact ⟨rfl, .inl ⟨he, rfl⟩⟩
    · have hc := hh.cstring hok h0 hp
      obtain rfl := cstr_uniq s' s _ hs'.2.2 h0 hs'.2.1 hc.2.1
      exact ⟨rfl, .inr ⟨cs, fd, hfs, hfd, hlt, rfl, rfl⟩⟩

/-! ## Updating owned bytes -/

omit G in
/-- The ownership update of a `storeList` of a prefix `data` of an owned range. -/
theorem memOK_storeList {h h' : MemF Cell} {μ : Mem} {a : Addr} {p : Perm} {bs data : List Byte}
    (hok : MemOK h μ) (hh : HasB h a p bs) (hd : data.length ≤ bs.length)
    (hh' : ∀ x, get? h' x = if Mem.inRange a bs.length x then
      some ⟨p, (data ++ bs.drop data.length).getD (x - a).toNat 0⟩ else get? h x) :
    MemOK h' (μ.storeList a data) where
  sub x c hx := by
    rw [hh'] at hx
    simp only [Mem.storeList_apply]
    split at hx
    · rename_i hr
      obtain ⟨i, hi, rfl⟩ := (inRange_iff (by have := hh.noWrap hok; omega)).1 hr
      have hs := Mem.sub_add_ofNat a (i := i) (by have := hh.noWrap hok; omega)
      rw [hs] at hx
      rw [hok.sub _ _ (hh i hi)]
      simp only [Option.some.injEq] at hx; subst hx
      by_cases hd' : i < data.length
      · rw [if_pos (by simp [Mem.inRange, hs, hd'])]
        simp [hs, List.getD_eq_getElem?_getD, List.getElem?_append_left hd', List.getElem?_eq_getElem hd']
      · rw [if_neg (by simp [Mem.inRange, hs, hd'])]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt hd'),
          Nat.add_sub_cancel' (Nat.le_of_not_lt hd'), List.getElem?_eq_getElem hi]
    · rename_i hr
      have hr' : ¬ Mem.inRange a data.length x = true := fun h => hr (by
        simp only [Mem.inRange, decide_eq_true_eq] at h ⊢; omega)
      rw [if_neg hr']; exact hok.sub _ _ hx
  user x c hx := by
    rw [hh'] at hx
    split at hx
    · rename_i hr
      obtain ⟨i, hi, rfl⟩ := (inRange_iff (by have := hh.noWrap hok; omega)).1 hr
      exact hh.user hok hi
    · exact hok.user _ _ hx

/-! ## `read` -/

theorem wp_sys_read {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {f : Fd} {p : Perm}
    {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 11 = a) (hnr : r.x 17 = 63#64)
    (hfd : os.fds (r.x 10).toNat = some f) (hf1 : f ≠ .out 1) (hf2 : f ≠ .out 2)
    (hlen : bs.length = (r.x 12).toNat) (hpw : p.w = true) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesAt a p bs -∗
      (∀ v data os', ⌜ReadRes os (r.x 10).toNat (r.x 12).toNat v data os'⌝ -∗ osIs os' -∗
        bytesAt a p (data ++ bs.drop data.length) -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      ((∃ f, os.fds (r.x 10).toNat = some f ∧ f ≠ .out 1 ∧ f ≠ .out 2) ∧
        μ.writable (r.x 11) (r.x 12).toNat ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨
        (os.fds (r.x 10).toNat = some .input ∧ ∃ bs : List Byte, bs.length ≤ (r.x 12).toNat ∧
          o = .ret (BitVec.ofNat 64 bs.length) (μ.storeList (r.x 11) bs) os) ∨
        (∃ cs off, os.fds (r.x 10).toNat = some (.file cs off) ∧
          ∃ k, k ≤ (r.x 12).toNat ∧ k ≤ cs.length - off ∧
            (0 < k ∨ (r.x 12).toNat = 0 ∨ cs.length ≤ off) ∧
            o = .ret (BitVec.ofNat 64 k) (μ.storeList (r.x 11) ((cs.drop off).take k))
              { os with fds := Sys.updFd os.fds (r.x 10).toNat (some (.file cs (off + k))) }))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  iintro #Hi Hos Hb K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := bytesQ_lookup _ _ $$ Hauth Hb
  have hw : μ.writable (r.x 11) (r.x 12).toNat := by
    rw [← hlen]; exact hh.can hok (hh.noWrap hok) _ hpw
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨⟨f, hfd, hf1, hf2⟩, hw, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  obtain ⟨data, hres, rfl⟩ : ∃ data, ReadRes os0 (r.x 10).toNat (r.x 12).toNat v data os' ∧
      μ' = μ.storeList (r.x 11) data := by
    rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨hin, d, hd, ho⟩ | ⟨cs, off, hcs, k, hk, hk', hk0, ho⟩ <;>
      cases ho
    · exact ⟨[], .inl ⟨he, rfl, rfl⟩, (Mem.storeList_nil _ _).symm⟩
    · exact ⟨d, .inr (.inl ⟨hin, hd, rfl, rfl⟩), rfl⟩
    · exact ⟨_, .inr (.inr ⟨cs, off, hcs, k, hk, hk', hk0, rfl, rfl, rfl⟩), rfl⟩
  have hdl := hres.len
  imod osIs_update os' $$ Hos0 Hos with ⟨Hos0, Hos⟩
  imod (bytesQ_update (p' := p) bs (data ++ bs.drop data.length) (r.x 11) (by simp; omega)
    (by have := hh.noWrap hok; have := (r.x 11).isLt; omega)) $$ Hauth Hb
    with ⟨%h', Hauth, Hb, %hh'⟩
  ihave Hcl := hh.cleanI (h' := h') (μ' := μ.storeList (r.x 11) data) hpw
    (fun x hx => by rw [hh', hx]; rfl)
    (fun x hx => by
      have : Mem.inRange (r.x 11) data.length x = false := by
        simp only [Mem.inRange, decide_eq_false_iff_not, Nat.not_lt] at hx ⊢; omega
      simp [this]) $$ Hcl
  imodintro
  iexists h'
  iframe Hauth Hos0 Hcl
  isplitr
  · ipureintro; exact memOK_storeList hok hh (by omega) hh'
  · iapply K $$ %v %data %os' %hres Hos Hb

/-! ## `clock_gettime` -/

theorem wp_sys_clock_gettime {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {p : Perm}
    {w : BitVec (8 * 16)} {a : Addr} (htx : TextPC r.pc) (ha : r.x 11 = a) (hnr : r.x 17 = 113#64) (hpw : p.w = true) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ ptsN a (.own 1) p 16 w -∗
      (∀ v w', ⌜Sys.isErr v ∨ v = 0⌝ -∗ osIs os -∗ ptsN a (.own 1) p 16 w' -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      (μ.writable (r.x 11) 16 ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ w : BitVec 128, o = .ret 0 (μ.store (r.x 11) 16 w) os)) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  iintro #Hi Hos Hb K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := ptsN_lookup 16 _ _ (by decide) $$ Hauth Hb
  have hw : μ.writable (r.x 11) 16 := by
    have hu := hh.user hok (by decide)
    refine ⟨?_, fun i hi => ⟨_, hok.sub _ _ (hh.at (by decide) hi), hpw⟩⟩
    -- the last byte is owned too, so the range does not wrap
    have hl := hok.user _ _ (hh.at (i := 15) (by decide) (by decide))
    have := hu.1; have := hl.1; simp only [Sys.userTop] at *
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at *
    omega
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hw, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2 with ⟨v', he, ho⟩ | ⟨w', ho⟩ <;> cases ho
  · imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact hok
    · have hv : Sys.isErr v ∨ v = 0 := .inl he
      iapply K $$ %v %w %hv Hos Hb
  · imod (ptsN_update 16 (r.x 11) w w' (by decide)) $$ Hauth Hb with ⟨%h', Hauth, Hb, %hh'⟩
    ihave Hcl := cleanI_store (μ := μ) hh hpw hh' $$ Hcl
    imodintro
    iexists h'
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact memOK_store hok hh hh'
    · have hv : Sys.isErr (0 : BitVec 64) ∨ (0 : BitVec 64) = 0 := .inr rfl
      iapply K $$ %0 %w' %hv Hos Hb

/-! ## `mmap`, `munmap`, `mprotect` -/

/-- `mmap`: the proof gets the fresh bytes below `Sys.userTop`. -/
theorem wp_sys_mmap {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} (htx : TextPC r.pc)
    (hnr : r.x 17 = 222#64) (ha : r.x 10 = 0) (hlen : 0 < (r.x 11).toNat)
    (hfl : (r.x 13).toNat = Sys.MAP_PRIVATE_ANON) (hfd : r.x 14 = -1) (hof : r.x 15 = 0) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗
      (∀ v L, ⌜(Sys.isErr v ∧ L = 0) ∨
          (MmapK v (pageUp (r.x 11).toNat) ∧ L = lowLen v (pageUp (r.x 11).toNat))⌝ -∗
        bytesAt v (Perm.ofProt (r.x 12)) (List.replicate L 0) -∗ osIs os -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      (r.x 10 = 0 ∧ 0 < (r.x 11).toNat ∧ (r.x 13).toNat = Sys.MAP_PRIVATE_ANON ∧ r.x 14 = -1 ∧
        r.x 15 = 0 ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨ ∃ base : Addr, Sys.pageAligned base ∧
        base.toNat + pageUp (r.x 11).toNat ≤ Sys.taskTop ∧ μ.free base (pageUp (r.x 11).toNat) ∧
        (base.toNat + pageUp (r.x 11).toNat ≤ Mem.clintBase ∨
          Mem.clintBase + Mem.clintSize ≤ base.toNat) ∧
        o = .ret base (μ.mapZero base (pageUp (r.x 11).toNat) (Perm.ofProt (r.x 12))) os)) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  iintro #Hi Hos K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, (hst μ _).2 ⟨ha, hlen, hfl, hfd, hof, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2.2.2.2 with ⟨v', he, ho⟩ |
      ⟨base, hal, htop, hfree, hcl, ho⟩ <;> cases ho
  · imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact hok
    · have hv : (Sys.isErr v ∧ 0 = 0) ∨
          (MmapK v (pageUp (r.x 11).toNat) ∧ 0 = lowLen v (pageUp (r.x 11).toNat)) := .inl ⟨he, rfl⟩
      iapply K $$ %v %0 %hv
      · simp only [List.replicate, bytesQ_nil]; iempintro
      · iexact Hos
  · have hle : lowLen v (pageUp (r.x 11).toNat) ≤ pageUp (r.x 11).toNat := Nat.min_le_left _ _
    have hL : lowLen v (pageUp (r.x 11).toNat) < 2 ^ 64 := by
      simp [Sys.taskTop] at htop; omega
    imod (bytes_alloc (Perm.ofProt (r.x 12)) (lowLen v (pageUp (r.x 11).toNat)) v (fun x hx => by
        cases hc : get? h x with
        | none => rfl
        | some c =>
          have := hok.sub _ _ hc; rw [Mem.mem_free_none hfree (inRange_mono hle hx)] at this; cases this)
      hL) $$ Hauth with ⟨%h', Hauth, Hb, %hh'⟩
    ihave Hcl := cleanI_mono (h' := h')
      (μ' := μ.mapZero v (pageUp (r.x 11).toNat) (Perm.ofProt (r.x 12))) (fun x c hc _ hd => by
        refine ⟨?_, hd⟩
        rw [hh' x]
        split
        · rename_i hr
          have := hok.sub _ _ hc
          rw [Mem.mem_free_none hfree (inRange_mono hle hr)] at this; cases this
        · exact hc) $$ Hcl
    imodintro
    iexists h'
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro
      refine ⟨fun x c hx => ?_, fun x c hx => ?_⟩
      · rw [hh'] at hx
        simp only [Mem.mapZero_apply]
        split at hx
        · rename_i hr; rw [if_pos (inRange_mono hle hr)]; exact hx
        · rename_i hr
          have hs := hok.sub _ _ hx
          rw [if_neg]; · exact hs
          intro hr'; rw [Mem.mem_free_none hfree hr'] at hs; cases hs
      · rw [hh'] at hx
        split at hx
        · rename_i hr
          obtain ⟨i, hi, rfl⟩ := (inRange_iff (by omega)).1 hr
          simp only [lowLen] at hi
          simp only [UserAddr, Mem.inClint, Sys.userTop, Sys.taskTop, Mem.clintBase,
            Mem.clintSize] at htop hcl hi ⊢
          have : (v + BitVec.ofNat 64 i).toNat = v.toNat + i := by
            simp [BitVec.toNat_add]; omega
          rw [this]; omega
        · exact hok.user _ _ hx
    · have hv : (Sys.isErr v ∧ lowLen v (pageUp (r.x 11).toNat) = 0) ∨
          (MmapK v (pageUp (r.x 11).toNat) ∧
            lowLen v (pageUp (r.x 11).toNat) = lowLen v (pageUp (r.x 11).toNat)) :=
        .inr ⟨⟨hal, htop, hcl⟩, rfl⟩
      iapply K $$ %v %_ %hv Hb Hos

/-- `munmap(a, n)` of owned bytes `bs` at `a`: all of the `pageUp n` bytes, or
those below `Sys.userTop` (the rest nobody owns). -/
theorem wp_sys_munmap_low {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {p : Perm}
    {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 10 = a) (hnr : r.x 17 = 215#64)
    (hal : Sys.pageAligned (r.x 10))
    (hlen : bs.length = pageUp (r.x 11).toNat ∨
      (bs.length = lowLen a (pageUp (r.x 11).toNat) ∧ a.toNat + pageUp (r.x 11).toNat ≤ 2 ^ 64)) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesAt a p bs -∗
      (∀ v bs', ⌜(Sys.isErr v ∧ bs' = bs) ∨ (v = 0 ∧ bs' = [])⌝ -∗
        bytesAt a p bs' -∗ osIs os -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      (Sys.pageAligned (r.x 10) ∧ ((215#64).toNat = Sys.nr_munmap ∨ μ.mapped (r.x 10) (r.x 11).toNat) ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨
        ((215#64).toNat = Sys.nr_mprotect ∧
          o = .ret 0 (μ.protect (r.x 10) (pageUp (r.x 11).toNat) (Perm.ofProt (r.x 12))) os) ∨
        ((215#64).toNat = Sys.nr_munmap ∧ o = .ret 0 (μ.unmap (r.x 10) (pageUp (r.x 11).toNat)) os))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  iintro #Hi Hos Hb K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := bytesQ_lookup _ _ $$ Hauth Hb
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hal, .inl (by decide), .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨hc, -⟩ | ⟨-, ho⟩
  · cases ho
    imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact hok
    · have hv : (Sys.isErr v ∧ bs = bs) ∨ (v = 0 ∧ bs = []) := .inl ⟨he, rfl⟩
      iapply K $$ %v %bs %hv Hb Hos
  · exact absurd hc (by decide)
  · cases ho
    have hw := hh.noWrap hok
    -- the unmapped range does not wrap, and owns nothing beyond `bs`
    have hN : (r.x 10).toNat + pageUp (r.x 11).toNat ≤ 2 ^ 64 := by
      rcases hlen with h1 | ⟨-, h2⟩
      · rw [← h1]; omega
      · exact h2
    have hbeyond : ∀ x c, get? h x = some c → Mem.inRange (r.x 10) (pageUp (r.x 11).toNat) x = true →
        Mem.inRange (r.x 10) bs.length x = true := by
      intro x c hx hr
      rcases hlen with h1 | ⟨h1, -⟩
      · rw [h1]; exact hr
      · have hu := (hok.user _ _ hx).1
        simp only [Mem.inRange, decide_eq_true_eq, lowLen, Sys.userTop] at hr hu h1 ⊢
        rw [h1]
        refine Nat.lt_min.2 ⟨hr, ?_⟩
        have hxl := x.isLt
        have hal' := (r.x 10).isLt
        by_cases hxa : (r.x 10).toNat ≤ x.toNat
        · have e : (x - r.x 10).toNat = x.toNat - (r.x 10).toNat := by rw [BitVec.toNat_sub]; omega
          rw [e] at hr ⊢; omega
        · exfalso
          have e : (x - r.x 10).toNat = 2 ^ 64 - (r.x 10).toNat + x.toNat := by
            rw [BitVec.toNat_sub]; omega
          rw [e] at hr; omega
    ihave ⟨Hb, Hcl⟩ := cleanI_frame bs (r.x 10) $$ Hcl Hb
    have hbl := hh.below hok
    imod (bytes_free bs (r.x 10) (by simp only [Sys.userTop] at hbl; omega)) $$
      Hauth Hb with ⟨%h', Hauth, %hh'⟩
    ihave Hcl := Hcl $$ %h' %(μ.unmap (r.x 10) (pageUp (r.x 11).toNat)) %(fun x c hn hc _ hd => by
      have hn' := not_inRange (by omega) hn
      have hr : Mem.inRange (r.x 10) (pageUp (r.x 11).toNat) x = false := by
        cases hr : Mem.inRange (r.x 10) (pageUp (r.x 11).toNat) x
        · rfl
        · rw [hbeyond x c hc hr] at hn'; cases hn'
      rw [hh' x, hn']; exact ⟨hc, hd⟩)
    imodintro
    iexists h'
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro
      refine ⟨fun x c hx => ?_, fun x c hx => ?_⟩
      · rw [hh'] at hx
        simp only [Mem.unmap_apply]
        split at hx
        · cases hx
        · rename_i hr
          rw [if_neg]; · exact hok.sub _ _ hx
          intro hr'; exact hr (hbeyond x c hx hr')
      · rw [hh'] at hx
        split at hx
        · cases hx
        · exact hok.user _ _ hx
    · have hv : (Sys.isErr (0 : BitVec 64) ∧ ([] : List Byte) = bs) ∨
          ((0 : BitVec 64) = 0 ∧ ([] : List Byte) = []) := .inr ⟨rfl, rfl⟩
      iapply K $$ %0 %([] : List Byte) %hv
      · simp only [bytesQ_nil]; iempintro
      · iexact Hos

theorem wp_sys_munmap {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {p : Perm}
    {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 10 = a) (hnr : r.x 17 = 215#64) (hal : Sys.pageAligned (r.x 10))
    (hlen : bs.length = (r.x 11).toNat) (hpg : bs.length % pageSize = 0) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesAt a p bs -∗
      (∀ v bs', ⌜(Sys.isErr v ∧ bs' = bs) ∨ (v = 0 ∧ bs' = [])⌝ -∗
        bytesAt a p bs' -∗ osIs os -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} :=
  wp_sys_munmap_low htx ha hnr hal (.inl (by rw [← hlen, pageUp_of_aligned hpg]))

theorem wp_sys_mprotect {E : CoPset} {r : ARegs} {Φ : Byte → IP} {os : OS} {p : Perm}
    {bs : List Byte} {a : Addr} (htx : TextPC r.pc) (ha : r.x 10 = a) (hnr : r.x 17 = 226#64) (hal : Sys.pageAligned (r.x 10))
    (hlen : bs.length = (r.x 11).toNat) (hpg : bs.length % pageSize = 0) :
    ⊢ instrAt r.pc ecallInsn -∗ osIs os -∗ bytesAt a p bs -∗
      (∀ v p', ⌜(Sys.isErr v ∧ p' = p) ∨ (v = 0 ∧ p' = Perm.ofProt (r.x 12))⌝ -∗
        bytesAt a p' bs -∗ osIs os -∗
        WP (AExpr.run ⟨r.pc + 4, updX r.x 10 v, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  subst ha
  have hst : ∀ μ o, sysStep (r.x 17) (sysArgs r) μ os o ↔
      (Sys.pageAligned (r.x 10) ∧ ((226#64).toNat = Sys.nr_munmap ∨ μ.mapped (r.x 10) (r.x 11).toNat) ∧
      ((∃ v, Sys.isErr v ∧ o = .ret v μ os) ∨
        ((226#64).toNat = Sys.nr_mprotect ∧
          o = .ret 0 (μ.protect (r.x 10) (pageUp (r.x 11).toNat) (Perm.ofProt (r.x 12))) os) ∨
        ((226#64).toNat = Sys.nr_munmap ∧ o = .ret 0 (μ.unmap (r.x 10) (pageUp (r.x 11).toNat)) os))) := by
    intro μ o; rw [hnr]; unfold sysStep
    repeat rw [if_neg (by decide)]
    rw [if_pos (by decide)]; rfl
  iintro #Hi Hos Hb K
  iapply wp_ecall_ret htx (by rw [hnr]; decide) $$ Hi
  iintro %h %μ %os0 Hauth %hok Hos0 Hcl
  ihave %he := osIs_agree $$ Hos0 Hos
  subst he
  ihave %hh := bytesQ_lookup _ _ $$ Hauth Hb
  have hm : μ.mapped (r.x 10) (r.x 11).toNat := by
    rw [← hlen]; exact hh.can hok (hh.noWrap hok) _ rfl
  imodintro
  isplitr
  · ipureintro; exact ⟨_, (hst μ _).2 ⟨hal, .inr hm, .inl ⟨_, isErr_neg_one, rfl⟩⟩⟩
  iintro %v %μ' %os' %hs
  rcases ((hst μ _).1 hs).2.2 with ⟨v', he, ho⟩ | ⟨-, ho⟩ | ⟨hc, -⟩
  · cases ho
    imodintro
    iexists h
    iframe Hauth Hos0 Hcl
    isplitr
    · ipureintro; exact hok
    · have hv : (Sys.isErr v ∧ p = p) ∨ (v = 0 ∧ p = Perm.ofProt (r.x 12)) := .inl ⟨he, rfl⟩
      iapply K $$ %v %p %hv Hb Hos
  · cases ho
    rw [← hlen, pageUp_of_aligned hpg]
    have hw := hh.noWrap hok
    ihave ⟨Hb, Hcl⟩ := cleanI_frame bs (r.x 10) $$ Hcl Hb
    imod (bytesQ_update (p' := Perm.ofProt (r.x 12)) bs bs (r.x 10) rfl
      (by have := (r.x 10).isLt; omega)) $$ Hauth Hb with ⟨%h', Hauth, Hb, %hh'⟩
    ihave Hcl := Hcl $$ %h' %(μ.protect (r.x 10) bs.length (Perm.ofProt (r.x 12)))
      %(fun x c hn hc _ hd => by
        rw [hh' x, not_inRange (by omega) hn]; exact ⟨hc, hd⟩)
    imodintro
    iexists h'
    iframe Hauth Hos0 Hcl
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
          exact hh.user hok hi
        · exact hok.user _ _ hx
    · have hv : (Sys.isErr (0 : BitVec 64) ∧ Perm.ofProt (r.x 12) = p) ∨
          ((0 : BitVec 64) = 0 ∧ Perm.ofProt (r.x 12) = Perm.ofProt (r.x 12)) := .inr ⟨rfl, rfl⟩
      iapply K $$ %0 %(Perm.ofProt (r.x 12)) %hv Hb Hos
  · exact absurd hc (by decide)

end SafeJIT.Sep
