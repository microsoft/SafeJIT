import SafeJIT.X86.Jit.XG.CompilePassB
import SafeJIT.X86.Jit.XG.CompilePassC

/-! # `compile_pass`: from the field stores to the return (`0x4117a0` → return)

The initial compiler state `initState` out of the fields, then `xcp_mid` and `xcp_tl`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds xcp_ftr.Stmt]
  [SafeJIT.Holds xcp_dbg.Stmt] [SafeJIT.Holds install_code_spec.Stmt]
  [SafeJIT.Holds gen_step_spec.Stmt] [SafeJIT.Holds forget_all_spec.Stmt]
  [SafeJIT.Holds gen_prologue_spec.Stmt] [SafeJIT.Holds apply_fixups_spec.Stmt]

theorem xcp_walk {p : Addr} {fi : FnInfo} : fnRo p fi ⊢ ⌜fi.fc.WalkWF⌝ := by
  unfold fnRo; iintro ⟨%h, -⟩; ipureintro; exact h.2.2.2.2.2.2.1

set_option maxHeartbeats 16000000 in
/-- `compile_pass` from `0x4117a0` (all fields stored) to the return. -/
theorem xcp_b {E : CoPset} {Φ : Byte → IP} {g : Regs} {e : XGEnv} {Gr0 : Vector (BitVec 64) 16}
    {S ra ps pq pl pk pa : Addr} {dq : DFrac} {pm' : Perm} {inst : Bool} {nj : Nat} {Ee : Addr}
    {ob : List Byte} {nf : List (BitVec 64)}
    (hpr' : pm'.r = true) (hcfg : Cfg g) (hrip : g .RIP = 0x4117a0#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = e.fp) (h12 : (g .GPR)[12]! = e.j) (h7 : (g .GPR)[7]! = e.j)
    (h3 : (g .GPR)[3]! = 0#64) (h13 : (g .GPR)[13]!.setWidth 8 = if inst then 1#8 else 0#8)
    (hj : e.j = S + 0x30#64) (hal : S.toNat % 16 = 0) (hS : 8 * 29915 ≤ S.toNat)
    (hG4 : Gr0[4]! = S + 552#64) (hnf : nf.length = e.fi.fc.len) (hnj : nj ≤ 1000) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ codeAt 0x411957#64 xcpTail -∗ □ rtCtx e.pm -∗ □ Φ 1 -∗
      □ vmRo Ee ob -∗ □ objAt e.fp (.fn e.fi) -∗ □ fnRo e.fp e.fi -∗
      slots (S - BitVec.ofNat 64 (8 * 29915)) 29915 -∗ slots S 6 -∗ slots (S + 0x1e8#64) 2 -∗
      anyBytes (e.j + 345#64) 7 -∗ anyBytes (e.j + 378#64) 2 -∗ globalsInv -∗ joinSt nj -∗
      ptsN (S + 552#64 - 48) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S + 552#64 - 40) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S + 552#64 - 32) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S + 552#64 - 24) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S + 552#64 - 16) (.own 1) rwPerm 8 Gr0[14]! -∗ ptsN (S + 552#64 - 8) (.own 1) rwPerm 8 Gr0[15]! -∗
      bytesQ (S + 552#64) dq pm' (qword ra) -∗
      xjOs e.os -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗
      (∀ os', xjOs os' -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ rtWorld) -∗
      ptsN e.j (.own 1) rwPerm 8 e.fp -∗
      (ptsN (e.j + 8#64) (.own 1) rwPerm 8 0 ∗ ptsN (e.j + 16#64) (.own 1) rwPerm 4 0 ∗
        ptsN (e.j + 20#64) (.own 1) rwPerm 4 0 ∗ ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗
        mblock e.pmp (4 * e.i.fc.len) (List.replicate (4 * e.i.fc.len) 0) ∗
        ptsN (e.j + 32#64) (.own 1) rwPerm 8 0 ∗ ptsN (e.j + 40#64) (.own 1) rwPerm 4 0 ∗
        ptsN (e.j + 44#64) (.own 1) rwPerm 4 0 ∗ ptsN (e.j + 48#64) (.own 1) rwPerm 4 0 ∗
        ptsN (e.j + 52#64) (.own 1) rwPerm 4 0 ∗ bytesAt (e.j + 56#64) rwPerm (List.replicate 256 0) ∗
        ptsN (e.j + 312#64) (.own 1) rwPerm 4 0 ∗ ptsN (e.j + 316#64) (.own 1) rwPerm 4 0 ∗
        ptsN (e.j + 320#64) (.own 1) rwPerm 8 ps ∗ ptsN (e.j + 328#64) (.own 1) rwPerm 8 pq ∗
        ptsN (e.j + 336#64) (.own 1) rwPerm 8 pl ∗
        mblock ps e.i.fc.maxStack (List.replicate e.i.fc.maxStack 0) ∗
        mblock pq (4 * e.i.fc.maxStack) (List.replicate (4 * e.i.fc.maxStack) 0) ∗
        mblock pl (max e.i.fc.nlocals 1) (List.replicate (max e.i.fc.nlocals 1) 0) ∗
        ptsN (e.j + 344#64) (.own 1) rwPerm 1 0) -∗
      (ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗ mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
        ptsN (e.j + 360#64) (.own 1) rwPerm 8 e.nfp ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf) ∗
        ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
        mblock e.hdp (4 * e.i.fc.len) (List.replicate (4 * e.i.fc.len) 0xff) ∗
        ptsN (e.j + 376#64) (.own 1) rwPerm 1 1) -∗
      (ptsN (e.j + 377#64) (.own 1) rwPerm 1 0 ∗ ptsN (e.j + 380#64) (.own 1) rwPerm 4 0 ∗
        ptsN (e.j + 384#64) (.own 1) rwPerm 8 pk ∗
        mblock pk (max e.i.fc.maxStack 1) (List.replicate (max e.i.fc.maxStack 1) 0) ∗
        ptsN (e.j + 392#64) (.own 1) rwPerm 8 pa ∗
        mblock pa (8 * max e.i.fc.maxStack 1) (List.replicate (8 * max e.i.fc.maxStack 1) 0) ∗
        ptsN (e.j + 400#64) (.own 1) rwPerm 4 0 ∗ bytesAt (e.j + 404#64) rwPerm (List.replicate 4 0) ∗
        bytesAt (e.j + 408#64) rwPerm (List.replicate 32 0)) -∗
      (∀ f', ⌜XRet Gr0 (S + 552#64) ra f'⌝ -∗
        xcpQ e.fp e.fi inst (S + 552#64) e.lfp e.nfp e.i.lf nf.length nj f' -∗
        bytesQ (S + 552#64) dq pm' (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hct #Hrt #Hphi #Hvm #Hob #Hfn Hs H6 H1b0 A1 A2 Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr Hos Hfb Hrw
    HJ Hst Hlp Hv K
  ihave %hw := xcp_walk $$ Hfn
  ihave HSt := xcp_st_init (J := e.j) (pmp := e.pmp) (i := e.i) (e.hfc ▸ e.hms.2) (e.hfc ▸ e.hnl) $$ Hst
  ihave HL := xcp_lp_init (e := e) hnf (by rw [e.hfc]) $$ Hlp
  ihave HV := xcp_virt_init (e := e) $$ Hv
  ihave #HP : gP e Φ $$ []
  · unfold gP; isplitr
    · iexact Hrt
    isplitr
    · iexact Hphi
    · iexact Hfn
  ihave Hw : xgW e 29915 S (Jit.initState e.i) $$ [Hs Hos HSt HJ HL Hfb HV]
  · unfold xgW xgR
    isplitr
    · ipureintro; omega
    iframe Hs; iframe Hos; iframe HSt; iframe HJ; iframe HL; iframe Hfb; iframe HV
    ipureintro; exact xcp_XTL e.i
  iapply (xcp_mid (E := E) (Φ := Φ) (e := e) (N := 29915) (S := S) (by omega) hal
    hw g hcfg hrip h4 h12 h5 h7 h3) $$ Hc HP Hw
  iintro %g2 %⟨hcfg2, hrip2, hK⟩ HW
  obtain ⟨k4, k5, k12, k13, -, -⟩ := hK
  iapply (xcp_tl (E := E) (Φ := Φ) (g := g2) (e := e) (Gr0 := Gr0) (S := S) (S0 := S + 552#64)
    (ra := ra) (dq := dq) (pm := pm') (inst := inst) (nj := nj) (m := nf.length) (Ee := Ee) (ob := ob)
    hpr' hcfg2 hrip2 (k4.trans h4) (k5.trans h5) (k12.trans h12) (by rw [k13]; exact h13) rfl hG4 hj hnf
    hal hnj) $$ Hc Hct HP Hvm Hob HW Hrw H6 H1b0 A1 A2 Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K

end SafeJIT.X86.Sep.XCp
