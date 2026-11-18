import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterEq
import SafeJITX86.Jit.XJcIterHdG
import SafeJITX86.Jit.XJcIterTail
import SafeJITX86.Jit.XJcIterOpInv

/-! # One iteration of `jit_compile`'s main loop: a reachable instruction

From the `switch`'s target (or the unconditional guard of an instruction without type feedback)
through the instruction's code and the loop's tail to the loop's test. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xji_fnwf {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.CodeWF ∧ fi.fc.WalkWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact ⟨h.1, h.2.2.2.2.2.2.1⟩

/-- `xjcFr0` with the callee stack the tail uses split off. -/
theorem xji_fr_split {S p : Addr} {f : Regs} (hsl : 2056 ≤ S.toNat) :
    xjcFr0 S f p ⊢ slots (S - 312#64) 39 ∗ (slots (S - 312#64) 39 -∗ xjcFr0 S f p) := by
  unfold xjcFr0 xjcFr1
  iintro ⟨Hhi, Hlo, Hr⟩
  ihave ⟨Hlo1, Hlo2⟩ := (slots_split (b := S - 312#64) 218 39 (by bv_omega)).1 $$ Hlo
  iframe Hlo2
  iintro Hlo2
  iframe Hhi; iframe Hr
  iapply (slots_split (b := S - 312#64) 218 39 (by bv_omega)).2
  iframe

/-- `xjcFr0` with the callee stack split off. -/
theorem xji_fr_split2 {S p : Addr} {f : Regs} :
    xjcFr0 S f p ⊢ slots (S - 2056#64) 257 ∗ (slots (S - 2056#64) 257 -∗ xjcFr0 S f p) := by
  unfold xjcFr0 xjcFr1
  iintro ⟨Hhi, Hlo, Hr⟩
  iframe Hlo
  iintro Hlo
  iframe

section
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds xji_case.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]

/-- An instruction with its type feedback: `xji_case`, then the tail. -/
theorem xji_pfb {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc d : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat) (hfb : fb.length = fi.fc.len)
    (hpc : (Jit.xjTraj (xjcIn fi fb) n).1 = pc) (hn : pc < fi.fc.len)
    (hd : fi.fc.depthAt pc = (d : Int))
    (hfk : ¬ (Jit.collectsFeedback (fi.fc.byte pc) = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0))
    (hg : XJiC g S p pmp fi.codeP pc (fi.fc.byte pc) d) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2) -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40b78c#64⌝ -∗
        xjcPc S (Jit.xjTraj (xjcIn fi fb) (n + 1)).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
        bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) (n + 1)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  have e := Jit.xji_traj_pos (xjcIn fi fb) n d (by rw [hpc]; exact hn) (by rw [hpc]; exact hd)
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  rw [hpc, hfc] at e
  rw [e]
  dsimp only
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %hw := xji_fnwf $$ Hfn
  have hL : fi.fc.len ≤ 65535 := hw.1.2.1
  have hnx := Jit.xji_traj_next_le hw.2 n (by rw [hpc]; exact hn)
  rw [e] at hnx
  dsimp only at hnx
  rw [show (xjcIn fi fb).fc.len = fi.fc.len from rfl] at hnx
  have hpl : (Jit.xjTraj (xjcIn fi fb) n).2.pcMap.length = fi.fc.len := (Jit.xjtraj_pcMapOK _ n).1
  have hml := Jit.xji_insn_pml pc (fi.fc.byte pc) (d : Int) (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2
    (Jit.xjtraj_ok (xjcIn fi fb) n)
  have h1 : 1 ≤ opSize (fi.fc.byte pc) := by simp only [opSize]; omega
  iapply (xji_case (n := n) (pc := pc) (op := fi.fc.byte pc) (d := d) hS hsl hfb hpc hn rfl hd hfk
    (Jit.xji_insn_buf _ n _ _ _ hL) hg) $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst
  iintro %g1 %hT Hpc Hfr Hos Hfb Hst
  ihave ⟨Hs, Kf⟩ := xji_fr_split hsl $$ Hfr
  iapply xji_tail (fb := fb) hT hS hsl hn (by omega) (by omega) (by omega)
    (Jit.xjo5_guard_le pc (fi.fc.byte pc) d (xjcIn fi fb) n) (Jit.xji_insn_buf _ n _ _ _ hL)
    $$ HR HΦ Hfn Hpc Hs Hos Hst
  iintro %g2 %hg2 Hpc Hs Hos Hst
  ihave Hfr := Kf $$ Hs
  iapply K $$ %g2 %hg2 Hpc Hfr Hos Hfb Hst

/-- An instruction that collects type feedback but has none (`0x40b6ef`): an unconditional guard,
then the tail. -/
theorem xji_pnf {E : CoPset} {Φ : Byte → IP} {f g : Regs} {os : OS} {pm : Perm}
    {S p pmp : Addr} {fi : FnInfo} {fb : List Byte} {n pc : Nat}
    (hS : S.toNat % 16 = 0) (hsl : 2056 ≤ S.toNat)
    (hpc : (Jit.xjTraj (xjcIn fi fb) n).1 = pc) (hn : pc < fi.fc.len)
    (hd : 0 ≤ fi.fc.depthAt pc)
    (hfk : Jit.collectsFeedback (fi.fc.byte pc) = true ∧ Jit.fbAt (xjcIn fi fb) pc = 0)
    (hcfg : Cfg g) (hrip : g .RIP = 0x40b6ef#64) (h4 : (g .GPR)[4]! = S) (h14 : (g .GPR)[14]! = p)
    (h13 : (g .GPR)[13]! = BitVec.ofNat 64 pc) (h3 : (g .GPR)[3]! = BitVec.ofNat 64 (pc + 1))
    (h12 : (g .GPR)[12]! = BitVec.ofNat 64 (pc + opSize (fi.fc.byte pc))) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      xjcPc S pc -∗ xjcFr0 S f p -∗ xjOs os -∗ bytesQ fi.fbP (.own 1) rwPerm fb -∗
      xjSt (S + 0x60#64) pmp (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2) -∗
      (∀ g', ⌜XJcL g' S p pmp ∧ g' .RIP = 0x40b78c#64⌝ -∗
        xjcPc S (Jit.xjTraj (xjcIn fi fb) (n + 1)).1 -∗ xjcFr0 S f p -∗ xjOs os -∗
        bytesQ fi.fbP (.own 1) rwPerm fb -∗ xjSt (S + 0x60#64) pmp (Jit.xjTraj (xjcIn fi fb) (n + 1)).2 -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  have e := Jit.xji_traj_pos (xjcIn fi fb) n (fi.fc.depthAt pc).toNat (by rw [hpc]; exact hn)
    (by rw [hpc]; exact (Int.toNat_of_nonneg hd).symm)
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  have hpre := Jit.xjPreInsn_facts pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2
  rw [hpc, hfc, Jit.xji_insn_nofb hfk hpre.2.2.2.1] at e
  rw [e]
  dsimp only
  simp only [Nat.add_zero]
  iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
  ihave %hw := xji_fnwf $$ Hfn
  have hL : fi.fc.len ≤ 65535 := hw.1.2.1
  have hnx := Jit.xji_traj_next_le hw.2 n (by rw [hpc]; exact hn)
  rw [e] at hnx
  dsimp only at hnx
  rw [show (xjcIn fi fb).fc.len = fi.fc.len from rfl] at hnx
  have hpl : (Jit.xjTraj (xjcIn fi fb) n).2.pcMap.length = fi.fc.len := (Jit.xjtraj_pcMapOK _ n).1
  have hb := Jit.xji_traj_buf (xjcIn fi fb) n hL
  have h1 : 1 ≤ opSize (fi.fc.byte pc) := by simp only [opSize]; omega
  ihave ⟨Hs, Kf⟩ := xji_fr_split2 $$ Hfr
  iapply xji_hdg (pc := pc) (nx := pc + opSize (fi.fc.byte pc)) hcfg hrip h4 h14 h13 h3 h12 hS hsl
    hpre.2.2.2.1 (by rw [hpre.2.1]; omega) $$ HR HΦ Hs Hos Hst
  iintro %g1 %hT Hs Hos Hst
  rw [show xjiNfS (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2) =
    Jit.xjiG (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2) from rfl] at hT ⊢
  ihave Hfr := Kf $$ Hs
  ihave ⟨Hs, Kf⟩ := xji_fr_split hsl $$ Hfr
  iapply xji_tail (fb := fb) (s := Jit.xjiG (Jit.xjPreInsn pc (xjcIn fi fb) (Jit.xjTraj (xjcIn fi fb) n).2))
    hT hS hsl hn (by simp only [Jit.xjiG]; omega) (by simp only [Jit.xjiG]; omega) (by omega)
    (by simp only [Jit.xjiG, hpre.2.2.2.1, hpre.2.1]; simp) (by simp only [Jit.xjiG, hpre.2.1]; simp; omega)
    $$ HR HΦ Hfn Hpc Hs Hos Hst
  iintro %g2 %hg2 Hpc Hs Hos Hst
  ihave Hfr := Kf $$ Hs
  iapply K $$ %g2 %hg2 Hpc Hfr Hos Hfb Hst

end

end SafeJIT.X86.Sep
