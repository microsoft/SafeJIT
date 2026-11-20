import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterPos
import SafeJITX86.Jit.XJcIterHd3
import SafeJITX86.Jit.XJcIterDn

/-! # One iteration of `jit_compile`'s main loop (`xjc_iter`)

`0x40eb50` → `0x40ec8c`: the head reads `depth[pc]` (`xji_hda`); an unreachable instruction
only clears its pc map entries (`xji_dn`); a reachable one resets the abstract types at a jump
target (`xji_hdb`), dispatches on the opcode (`xji_hdc`) to its code (`xji_case`, or an
unconditional guard if it has no type feedback, `xji_hdg`) and runs the loop's tail (`xji_tail`). -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem xji_depth_lt (fc : FnCode) (pc : Nat) : fc.depthAt pc < 2 ^ 15 := by
  unfold FnCode.depthAt; split
  · have := @BitVec.toInt_lt 16 (fc.depth.getD pc 0); simpa using this
  · omega

variable [G : EngineGS]

/-- `xjcFr0` with the parts the jump-target test uses split off. -/
theorem xji_fr_split3 {S p : Addr} {f : Regs} :
    xjcFr0 S f p ⊢ slots (S - 2056#64) 257 ∗ slots (S + 8#64) 11 ∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p ∗
      (slots (S - 2056#64) 257 -∗ slots (S + 8#64) 11 -∗ ptsN (S + 0x60#64) (.own 1) rwPerm 8 p -∗
        xjcFr0 S f p) := by
  unfold xjcFr0 xjcFr1
  iintro ⟨Hhi, Hlo, Hp, Hr⟩
  iframe Hlo; iframe Hhi; iframe Hp
  iintro Hlo Hhi Hp
  iframe

variable [HG : HeapGS]
variable [SafeJIT.Holds xji_case.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.branch_fwd_spec.Stmt] [SafeJIT.Holds SafeJIT.X86.Sep.li_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.xh_forget_all_spec.Stmt]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
spec_holds xjc_iter := by
  obtain ⟨hcfg, h4, h14, h1⟩ := hg
  generalize hpcd : (Jit.xjTraj (xjcIn fi fb) n).1 = pc at hn ⊢
  have hfc : (xjcIn fi fb).fc = fi.fc := rfl
  have hpl : (Jit.xjTraj (xjcIn fi fb) n).2.pcMap.length = fi.fc.len := (Jit.xjtraj_pcMapOK _ n).1
  have hk1 : 1 ≤ opSize (fi.fc.byte pc) := by simp only [opSize]; omega
  by_cases hd : fi.fc.depthAt pc < 0
  · have e := Jit.xji_traj_neg (xjcIn fi fb) n (by rw [hpcd]; exact hn) (by rw [hpcd]; exact hd)
    rw [hpcd, hfc] at e
    rw [e]
    dsimp only
    iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
    ihave %hw := xji_fnwf $$ Hfn
    have hwk := Jit.xji_traj_walk hw.2 n (by rw [hpcd]; exact hn)
    rw [hpcd] at hwk
    have hop := hw.2 pc hwk hn
    have hL : fi.fc.len ≤ 65535 := hw.1.2.1
    ihave ⟨Hpm, Kst⟩ := xji_st_pm $$ Hst
    iapply xji_hda (P := (Jit.xjTraj (xjcIn fi fb) n).2.pcMap) g hcfg hrip h4 h14 h1 hn hop.1 (by omega)
      $$ HR Hfn Hpc Hpm
    iintro %g1 %⟨hc1, hr1, h41, h141, h11, h131, h31, -, -, -, h21, h121, -⟩ Hpc Hpm
    rw [if_pos hd] at hr1
    ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HR
    ihave #Hc := (xji_dn_code (G := G)) $$ Ht
    iapply xji_dn (k := opSize (fi.fc.byte pc)) hk1 (Jit.xj_opSize_le _) (by simp; omega) (by simp; omega)
      g1 hc1 hr1 h41 h11 h31 h21 h121 h131 $$ Hc Hpc Hpm
    iintro %g2 %⟨hc2, hr2, he2⟩ Hpc Hpm
    ihave Hst := Kst $$ %(Jit.xjiClr ((Jit.xjTraj (xjcIn fi fb) n).2.pcMap.set pc (-1)) (pc + 1)
      (opSize (fi.fc.byte pc) - 1)) %(by simp) Hpm
    iapply K $$ %g2 %⟨⟨hc2, by rw [he2 4 (by decide) (by decide) (by decide), h41],
      by rw [he2 14 (by decide) (by decide) (by decide), h141],
      by rw [he2 1 (by decide) (by decide) (by decide), h11]⟩, hr2⟩ Hpc Hfr Hos Hfb Hst
  · have hd0 : 0 ≤ fi.fc.depthAt pc := by omega
    have hdN : fi.fc.depthAt pc = ((fi.fc.depthAt pc).toNat : Int) := (Int.toNat_of_nonneg hd0).symm
    have hdl := xji_depth_lt fi.fc pc
    iintro #HR #HΦ #Hfn Hpc Hfr Hos Hfb Hst K
    ihave %hw := xji_fnwf $$ Hfn
    have hwk := Jit.xji_traj_walk hw.2 n (by rw [hpcd]; exact hn)
    rw [hpcd] at hwk
    have hop := hw.2 pc hwk hn
    have hTL := Jit.xji_traj_TL (xjcIn fi fb) n
    ihave ⟨Hpm, Kst⟩ := xji_st_pm $$ Hst
    iapply xji_hda (P := (Jit.xjTraj (xjcIn fi fb) n).2.pcMap) g hcfg hrip h4 h14 h1 hn hop.1 (by omega)
      $$ HR Hfn Hpc Hpm
    iintro %g1 %⟨hc1, hr1, h41, h141, h11, h131, h31, h61, h101, h151, -, h121, hdd⟩ Hpc Hpm
    rw [if_neg hd] at hr1
    obtain ⟨h51, h01⟩ := hdd hd0
    ihave Hst := Kst $$ %((Jit.xjTraj (xjcIn fi fb) n).2.pcMap.set pc (-1)) %(by simp) Hpm
    ihave ⟨Hlo, Hhi, Hp, Kf⟩ := xji_fr_split3 $$ Hfr
    iapply xji_hdb (i := xjcIn fi fb) (pc := pc)
      (s := Jit.xjiPm (Jit.xjTraj (xjcIn fi fb) n).2 ((Jit.xjTraj (xjcIn fi fb) n).2.pcMap.set pc (-1))) g1 hc1 hr1 h41 h141 h11 h131 h61 h101 h51 h01
      (by unfold Op.COUNT at hop; omega) (by omega) hS hsl hn rfl rfl hTL.1 hTL.2.2
      $$ HR HΦ Hfn Hlo Hhi Hp Hst
    iintro %g2 %⟨hc2, hr2, h42, h12, h62, h102, h02, hcs⟩ Hlo Hhi Hp Hst
    ihave Hfr := Kf $$ Hlo Hhi Hp
    have e3 := hcs 3 (by decide)
    have e5 := hcs 5 (by decide)
    have e12 := hcs 12 (by decide)
    have e13 := hcs 13 (by decide)
    have e14 := hcs 14 (by decide)
    have e15 := hcs 15 (by decide)
    iapply xji_hdc (fb := fb) (pc := pc) (d := (fi.fc.depthAt pc).toNat) g2 hc2 hr2 h42 (e14.trans h141) h12
      (e13.trans h131) (e3.trans h31) h62 h102 (e15.trans h151) (e12.trans h121) h02 (e5.trans h51) hn hop.1 hfb
      (by split <;> simp [Jit.xjFaState] <;> omega)
      $$ HR Hfn Hpc Hfb Hst
    iintro %g3 %hcase Hpc Hfb Hst
    rcases hcase with ⟨hfk, hgC⟩ | ⟨hfk, hfb0, hc3, hr3, h43, h143, h133, h33, h123⟩
    · have M := xji_pfb (E := E) (Φ := Φ) (f := f) (os := os) (pm := pm) hS hsl hfb hpcd hn hdN hfk hgC
      unfold Jit.xjPreInsn at M
      iapply M $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K
    · have M := xji_pnf (E := E) (Φ := Φ) (f := f) (os := os) (pm := pm) (fb := fb) (pmp := pmp) hS hsl hpcd hn hd0
        ⟨hfk, hfb0⟩ hc3 hr3 h43 h143 h133 h33 h123
      unfold Jit.xjPreInsn at M
      iapply M $$ HR HΦ Hfn Hpc Hfr Hos Hfb Hst K

end SafeJIT.X86.Sep
