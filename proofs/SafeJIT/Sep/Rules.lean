/-
Separation-logic rules for single instructions.

* `wp_run` lifts a step of the instruction language.
* `instrAt pc w` owns (persistently, read-only) an executable word `w` at
  `pc`; it is all a rule needs to fetch, whether the word is in `.text` or
  was written by the JIT.
* `wp_none`, `wp_load`, `wp_store` are the rules for instructions without,
  with a loading, and with a storing memory access (`Instr.access`).
-/
import SafeJIT.Sep.Points
import SafeJIT.Sep.Access
import Iris.ProgramLogic.Lifting

namespace SafeJIT.Sep
open SafeJIT.Proc SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-! ## Inversion of an instruction step -/

theorem AStep.inv_insn {r : ARegs} {m : AMem} {e' : AExpr} {m' : AMem} {i : Instr}
    (hf : Fetch m.mem r.pc i.encode) (hd : Instr.decode i.encode = some i)
    (hs : AStep (.run r) m e' m') :
    ∃ fl, e' = .run (i.next (r.st m) fl).regs ∧
      m' = ⟨(i.next (r.st m) fl).mem, (i.next (r.st m) fl).os⟩ := by
  cases hs with
  | insn i' fl hf' hd' _ =>
    have he : i'.encode = i.encode := Option.some.inj (hf'.2.2.symm.trans hf.2.2)
    have : i' = i := Option.some.inj (hd'.symm.trans (he ▸ hd))
    subst this; exact ⟨fl, rfl, rfl⟩
  | sysRet _ _ _ hf' _ => exact absurd (Option.some.inj (hf.2.2.symm.trans hf'.2.2)) i.encode_ne_ecall
  | sysExit _ hf' _ => exact absurd (Option.some.inj (hf.2.2.symm.trans hf'.2.2)) i.encode_ne_ecall

variable [G : EngineGS]

/-! ## Lifting -/

theorem wp_run {E : CoPset} {r : ARegs} {Φ : Byte → IP} :
    (∀ m, memInterp m ={E,∅}=∗ ⌜∃ e' m', AStep (.run r) m e' m'⌝ ∗
      ▷ ∀ e' m', ⌜AStep (.run r) m e' m'⌝ ={∅,E}=∗ memInterp m' ∗ WP e' @ Stuckness.NotStuck; E {{ Φ }})
    ⊢ WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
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

/-! ## Code -/

instance ptsN_persistent {p : Perm} : ∀ {n a w}, Persistent (ptsN a (.discard) p n w)
  | 0, _, _ => by simp only [ptsN]; infer_instance
  | n + 1, a, w => by
    have := @ptsN_persistent p n (a + 1) (w.extractLsb' 8 (8 * n))
    simp only [ptsN, ptsC]; infer_instance

/-- The executable word `w` at `pc`, owned read-only and coherent with the
instruction cache. -/
def instrAt (pc : Addr) (w : BitVec 32) : IP :=
  iprop(∃ p : Perm, ⌜p.x = true⌝ ∗ ptsN pc .discard p 4 w ∗ cleanN pc 4)

instance {pc w} : Persistent (instrAt pc w) := by
  simp only [instrAt]; infer_instance

theorem instrAt_fetch {h : MemF Cell} {μ : Mem} {pc : Addr} {w : BitVec 32} (htx : TextPC pc)
    (hok : MemOK h μ) :
    ⊢ (G.γm ↪●MAP h) -∗ cleanI h μ -∗ instrAt pc w -∗ ⌜Fetch μ pc w⌝ := by
  unfold instrAt
  iintro Hauth Hcl ⟨%p, %hpx, Hpts, #Hn⟩
  ihave %hh := ptsN_lookup 4 pc w (by decide) $$ Hauth Hpts
  ihave %hc := cleanI_clean 4 pc $$ Hcl Hn
  ipureintro
  exact ⟨htx, ⟨hh.can hok (by decide) (by decide) Perm.x hpx, hc⟩, hh.load hok (by decide)⟩

/-! ## Instruction rules -/

/-- An instruction without memory access. -/
theorem wp_none {E : CoPset} {i : Instr} {r : ARegs} {Φ : Byte → IP}
    (hi : i.access r = .none) (htx : TextPC r.pc) (hd : Instr.decode i.encode = some i) :
    ⊢ instrAt r.pc i.encode -∗
      ▷ (∀ fl m, WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hi H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hf := instrAt_fetch htx hok $$ Hauth Hcl Hi
  have hpre := (i.access_none hi m 0).1
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact ⟨_, _, AStep.insn i 0 hf hd hpre⟩
  iintro !> %e' %m' %hs
  obtain ⟨fl, rfl, rfl⟩ := AStep.inv_insn hf hd hs
  obtain ⟨-, hmem, hos⟩ := i.access_none hi m fl
  imod Hclose with -
  imodintro
  isplitl [Hauth Hos Hcl]
  · iexists h
    rw [hmem, hos]
    iframe Hauth Hos Hcl
    ipureintro; exact hok
  · iapply H

/-- A load of `n` bytes from owned memory. -/
theorem wp_load {E : CoPset} {i : Instr} {r : ARegs} {a : Addr} {n : Nat} {dq : DFrac} {p : Perm}
    {w : BitVec (8 * n)} {Φ : Byte → IP}
    (hi : i.access r = .load a n) (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (hal : a.toNat % n = 0)
    (hpr : p.r = true) (htx : TextPC r.pc) (hd : Instr.decode i.encode = some i) :
    ⊢ instrAt r.pc i.encode -∗ ptsN a dq p n w -∗
      ▷ (ptsN a dq p n w -∗ ∀ fl m, ⌜m.mem.load a n = some w⌝ -∗
        WP (AExpr.run (i.next (r.st m) fl).regs) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hn0 : 0 < n := by omega
  have hn8 : n ≤ 8 := by omega
  iintro #Hi Hpts H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hf := instrAt_fetch htx hok $$ Hauth Hcl Hi
  ihave %hh := ptsN_lookup n a w (by omega) $$ Hauth Hpts
  have hld := hh.load hok (by omega)
  have hpre := (i.access_load hi m 0).1 (dataAddr_of_user hn hal (hh.user hok hn0)) ⟨w, hld⟩
    (hh.can hok hn0 hn8 Perm.r hpr)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact ⟨_, _, AStep.insn i 0 hf hd hpre⟩
  iintro !> %e' %m' %hs
  obtain ⟨fl, rfl, rfl⟩ := AStep.inv_insn hf hd hs
  obtain ⟨-, hmem, hos⟩ := i.access_load hi m fl
  imod Hclose with -
  imodintro
  isplitl [Hauth Hos Hcl]
  · iexists h
    rw [hmem, hos]
    iframe Hauth Hos Hcl
    ipureintro; exact hok
  · iapply H $$ Hpts %fl %m %hld

/-- A store of `n` bytes to owned, writable memory. -/
theorem wp_store {E : CoPset} {i : Instr} {r : ARegs} {a : Addr} {n : Nat} {p : Perm}
    {w w' : BitVec (8 * n)} {Φ : Byte → IP}
    (hi : i.access r = .store a n w') (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8) (hal : a.toNat % n = 0)
    (hpr : p.r = true) (hpw : p.w = true) (htx : TextPC r.pc)
    (hd : Instr.decode i.encode = some i) :
    ⊢ instrAt r.pc i.encode -∗ ptsN a (.own 1) p n w -∗
      ▷ (ptsN a (.own 1) p n w' -∗ WP (AExpr.run ⟨r.pc + 4, r.x, r.f⟩) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run r) @ Stuckness.NotStuck; E {{ Φ }} := by
  have hn0 : 0 < n := by omega
  have hn8 : n ≤ 8 := by omega
  iintro #Hi Hpts H
  iapply wp_run
  simp only [memInterp]
  iintro %m ⟨%h, Hauth, %hok, Hos, Hcl⟩
  ihave %hf := instrAt_fetch htx hok $$ Hauth Hcl Hi
  ihave %hh := ptsN_lookup n a w (by omega) $$ Hauth Hpts
  have hpre := (i.access_store hi m 0).1 (dataAddr_of_user hn hal (hh.user hok hn0))
    (hh.can hok hn0 hn8 Perm.r hpr) (hh.can hok hn0 hn8 Perm.w hpw)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro; exact ⟨_, _, AStep.insn i 0 hf hd hpre⟩
  iintro !> %e' %m' %hs
  obtain ⟨fl, rfl, rfl⟩ := AStep.inv_insn hf hd hs
  have hnext := (i.access_store hi m fl).2
  imod (ptsN_update n a w w' (by omega)) $$ Hauth Hpts with ⟨%h', Hauth, Hpts, %hh'⟩
  imod Hclose with -
  imodintro
  rw [hnext]
  simp only [AState.regs]
  ihave Hcl := cleanI_store (μ := m.mem) hh hpw hh' $$ Hcl
  isplitl [Hauth Hos Hcl]
  · iexists h'
    iframe Hauth Hos Hcl
    ipureintro; exact memOK_store hok hh hh'
  · iapply H $$ Hpts

end SafeJIT.Sep
