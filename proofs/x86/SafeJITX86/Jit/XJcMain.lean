import SafeJITX86.SpecParam
import SafeJITX86.Jit.Intf.XJc
import SafeJITX86.Jit.XJcPc
import SafeJITX86.Sep.FmtEBase

/-! # `jit_compile`'s first half from its entry, loop iteration and loop test

`xjc_main` is `xjc_entry`, then the main loop (`xjc_iter`, `xjc_test`) by induction on
`len - pc` along the trajectory `xjTraj`: when the test fails (`pc ≥ len`) the state is
`xjLoopEnd`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xjc_traj_lt {i : Jit.JIn} {n : Nat} (h : (Jit.xjTraj i n).1 < i.fc.len) :
    (Jit.xjTraj i n).1 < (Jit.xjTraj i (n + 1)).1 := by
  simp only [Jit.xjTraj, if_pos h]
  have := (Jit.jexec (Jit.genStep (Jit.xjTraj i n).1) i (Jit.xjTraj i n).2).1.2
  omega

theorem xjc_traj_end {i : Jit.JIn} {m : Nat} (h : i.fc.len ≤ (Jit.xjTraj i m).1) :
    (Jit.xjTraj i m).2 = Jit.xjLoopEnd i := by
  rw [Jit.xjLoopEnd_eq]
  rcases Nat.le_total m i.fc.len with hm | hm
  · have := Jit.xjtraj_stuck i h (i.fc.len - m)
    rw [Nat.add_sub_cancel' hm] at this; rw [this]
  · have h2 : i.fc.len ≤ (Jit.xjTraj i i.fc.len).1 := by
      have := Jit.xjtraj_pc_ge i i.fc.len; omega
    have := Jit.xjtraj_stuck i h2 (m - i.fc.len)
    rw [Nat.add_sub_cancel' hm] at this; rw [this]

variable [G : EngineGS] [HG : HeapGS]

omit HG in
theorem xjcPc_slot (S : Addr) (pc : Nat) : xjcPc S pc ⊢ slots S 1 := by
  unfold xjcPc anyBytes
  iintro ⟨Hp, %bs, %hbs, Hb⟩
  rw [ptsN_eq_bytes]
  ihave H : bytesAt S rwPerm (bytesOf 4 (BitVec.ofNat 32 pc) ++ bs) $$ [Hp Hb]
  · iapply (bytesQ_append _ _ _).2; isplitl [Hp]
    · iexact Hp
    · simp only [bytesOf_length]; iexact Hb
  iapply bytes_slots 1 S _ (by simp [hbs]) $$ H

omit HG in
theorem xjc_fnRo_wf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.1

variable [SafeJIT.Holds xjc_iter.Stmt] [SafeJIT.Holds xjc_test.Stmt]

theorem xjc_loop {E : CoPset} {Φ : Byte → IP} {f : Regs} {os : OS} {pm : Perm} {S p pmp : Addr}
    {fi : FnInfo} {fb : List Byte} (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hfb : fb.length = fi.fc.len) (hL : fi.fc.len ≤ 65535) :
    ∀ k n g, fi.fc.len - (Jit.xjTraj (xjcIn fi fb) n).1 ≤ k →
      (Jit.xjTraj (xjcIn fi fb) n).1 < fi.fc.len → XJcL g S p pmp → g .RIP = 0x40eb50#64 →
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S (Jit.xjTraj (xjcIn fi fb) n).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
      bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) n).2 -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40ec99#64⌝ -∗
        slots S 1 -∗ xjcFr0 S f p -∗ xjOs os -∗
        bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjLoopEnd (xjcIn fi fb)) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro k
  induction k with
  | zero => intro n g hk hn; omega
  | succ k ih =>
    intro n g hk hn hg hrip
    iintro #HC #HΦ #Hfn Hpc Hfr Hos Hfb HJ K
    iapply xjc_iter (n := n) hg hrip hS hsl hfb hn $$ HC HΦ Hfn Hpc Hfr Hos Hfb HJ
    iintro %g' %⟨hg', hr'⟩ Hpc Hfr Hos Hfb HJ
    have hlt := xjc_traj_lt hn
    have hle := Jit.xjtraj_pc_le (xjcIn fi fb) (n + 1)
    iapply xjc_test (pc := (Jit.xjTraj (xjcIn fi fb) (n + 1)).1) hg' hr'
      (by change _ < fi.fc.len + 6 at hle; omega) $$ HC Hfn Hpc
    iintro %g'' %⟨hg'', hr''⟩ Hpc
    by_cases h : (Jit.xjTraj (xjcIn fi fb) (n + 1)).1 < fi.fc.len
    · rw [if_pos h] at hr''
      iapply ih (n + 1) g'' (by omega) h hg'' hr'' $$ HC HΦ Hfn Hpc Hfr Hos Hfb HJ K
    · rw [if_neg h] at hr''
      rw [xjc_traj_end (i := xjcIn fi fb) (m := n + 1) (by show fi.fc.len ≤ _; omega)]
      iapply K $$ %g'' %⟨hg'', hr''⟩ [Hpc] Hfr Hos Hfb HJ
      iapply xjcPc_slot $$ Hpc

variable [SafeJIT.Holds xjc_entry.Stmt]

spec_holds xjc_main := by
  iintro #HC #HΦ #Hfn Hs Hos Hfb K
  ihave %hwf := xjc_fnRo_wf $$ Hfn
  obtain ⟨hd0, hL, -⟩ := hwf
  have hlen : 0 < fi.fc.len := Jit.xj_depthAt_nonneg (m := fi.fc) (pc := 0) (by omega)
  have hS : (xjcS (f .GPR)[4]!).toNat % 16 = 0 := by
    unfold xjcS; simp only [xjcN] at hsl; bv_omega
  have hsl' : 2056 ≤ (xjcS (f .GPR)[4]!).toNat := by
    unfold xjcS; simp only [xjcN] at hsl; bv_omega
  iapply xjc_entry hcfg hrip hal hsl hp hfb $$ HC HΦ Hfn Hs Hos
  iintro %g %pmp %⟨hg, hr⟩ Hpc Hfr Hos HJ
  have L := xjc_loop (E := E) (Φ := Φ) (f := f) (os := os) (pm := pm) hS hsl' hfb hL (fi.fc.len) 0 g
    (by simp [Jit.xjTraj]) (by simpa [Jit.xjTraj] using hlen) hg hr
  rw [show Jit.xjTraj (xjcIn fi fb) 0 = (0, Jit.xjStart (xjcIn fi fb)) from rfl] at L
  iapply L $$ HC HΦ Hfn Hpc Hfr Hos Hfb HJ
  iintro %g' %⟨⟨hc', h4', h14', h1'⟩, hr'⟩ Hs Hfr Hos Hfb HJ
  iapply K $$ %g' %pmp %⟨hc', hr', h4', h14', h1'⟩ [Hs Hfr] Hos Hfb HJ
  unfold xjcFr; isplitl [Hs]
  · iexact Hs
  · iexact Hfr

end SafeJIT.X86.Sep
