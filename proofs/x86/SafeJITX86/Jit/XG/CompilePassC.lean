import SafeJITX86.Jit.XG.CompilePassD
import SafeJITX86.BridgeMemAluSib6

/-! # `compile_pass`: the tail (`0x4113b9`): failed? install? the debugging output, return -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS] [SafeJIT.Holds free_spec.Stmt] [SafeJIT.Holds xcp_ftr.Stmt]
  [SafeJIT.Holds xcp_dbg.Stmt] [SafeJIT.Holds install_code_spec.Stmt]

theorem xcp_closeW {e : XGEnv} {N : Nat} {S : Addr} {s : Jit.JS} :
    xgW e N S s ∗ (∀ os', xjOs os' -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ rtWorld) ∗
      slots S 6 ∗ slots (S + 0x1b0#64) 1 ∗ anyBytes (e.j + 345#64) 7 ∗ anyBytes (e.j + 377#64) 7 ⊢
    slots (S - BitVec.ofNat 64 (8 * N)) N ∗ rtWorld ∗ xcpT e S := by
  iintro ⟨HW, Hrw, H6, H1, A1, A2⟩
  unfold xgW
  icases HW with ⟨-, Hs, HR⟩
  ihave ⟨Hos, Hfb, HT⟩ := xcp_openT $$ [HR H6 H1 A1 A2]
  · iframe
  iframe Hs HT
  iapply Hrw $$ Hos Hfb

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem xcp_tl {E : CoPset} {Φ : Byte → IP} {g : Regs} {e : XGEnv} {Gr0 : Vector (BitVec 64) 16}
    {S S0 ra : Addr} {dq : DFrac} {pm : Perm} {inst : Bool} {nj m : Nat} {Ee : Addr} {ob : List Byte}
    (hpm : pm.r = true) (hcfg : Cfg g) (hrip : g .RIP = 0x4113b9#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = e.fp) (h12 : (g .GPR)[12]! = e.j)
    (h13 : (g .GPR)[13]!.setWidth 8 = if inst then 1#8 else 0#8)
    (hS : S0 = S + 488#64) (hG4 : Gr0[4]! = S0) (hj : e.j = S + 0x30#64) (hm : m = e.fi.fc.len)
    (hal : S.toNat % 16 = 0) (hnj : nj ≤ 1000) :
    ⊢ codeAt 0x4112c0#64 xcpCode -∗ codeAt 0x411537#64 xcpTail -∗ gP e Φ -∗ □ vmRo Ee ob -∗
      □ objAt e.fp (.fn e.fi) -∗ xgW e 29923 S (Jit.compile e.i) -∗
      (∀ os', xjOs os' -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ rtWorld) -∗
      slots S 6 -∗ slots (S + 0x1b0#64) 1 -∗ anyBytes (e.j + 345#64) 7 -∗ anyBytes (e.j + 377#64) 7 -∗
      globalsInv -∗ joinSt nj -∗
      ptsN (S0 - 48) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[14]! -∗ ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[15]! -∗
      bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f'⌝ -∗ xcpQ e.fp e.fi inst S0 e.lfp e.nfp e.i.lf m nj f' -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Hct #HP #Hvm #Hob HW
  ihave #Hrt := (gP_ctx (e := e) (Φ := Φ)) $$ HP
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G e.pm) $$ Hrt
  ihave ⟨%hsp, HW⟩ := xgW_sp $$ HW
  iintro Hrw H6 H1b0 A1 A2 Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  generalize hG : g .GPR = G0 at *
  -- cmpb $0x0,0x188(%rsp); jne 0x411537
  ihave ⟨Hf, Kf⟩ := xcp_failed $$ HW
  unfold xjFailed
  rw [ptsN_eq_bytes 1 (e.j + 344#64) (if (Jit.compile e.i).failed then 1 else 0)]
  have hb : G0[4]! + 392#64 = e.j + 344#64 := by rw [h4, hj]; bv_omega
  xstep Hc with Hf (v := if (Jit.compile e.i).failed then 1 else 0)
  all_goals try (rw [hb])
  all_goals try pside
  rw [← ptsN_eq_bytes 1 (e.j + 344#64) (if (Jit.compile e.i).failed then 1 else 0)]
  ihave HW := Kf $$ Hf
  have hg : f .GPR = G0 := by rw [hgpr]
  clear hgpr
  xstep Hc
  have hg2 : f .GPR = G0 := by first | rw [hgpr] | rw [hgpr, hg]
  clear hgpr hg
  split at hrip
  · rename_i hfl
    replace hrip : f .RIP = 0x411537#64 := by rw [hrip]; decide
    xstep Hct
    have hg3 : f .GPR = G0 := by first | rw [hgpr] | rw [hgpr, hg2]
    clear hgpr hg2
    xstep Hct
    have hg2 : f .GPR = G0 := by first | rw [hgpr] | rw [hgpr, hg3]
    clear hgpr hg3
    have h4' : (f .GPR)[4]! = S := by rw [hg2, h4]
    have h5' : (f .GPR)[5]! = e.fp := by rw [hg2, h5]
    ihave ⟨Hsl, Hw, HT⟩ := xcp_closeW $$ [HW Hrw H6 H1b0 A1 A2]
    · iframe
    split at hrip
    · rename_i hjn
      rw [h13] at hjn
      cases inst
      · exact absurd hjn (by decide)
      -- `trace_jit`'s failure line
      have hs := slots_split_top (a := S - BitVec.ofNat 64 (8 * 29923)) (b := S - 2056#64) (k := 29923) 257
        (by omega) (by bv_omega)
      ihave ⟨Hsl, Hs2⟩ := hs.1 $$ Hsl
      iapply xcp_ftr (pm := e.pm) hcfg hrip h4' h5' hal (by omega) $$ Hrt Hvm Hob Hs2 Hw
      iintro %g' %⟨hcfg', hrip', h4''⟩ Hs2 Hw
      ihave Hsl := hs.2 $$ [Hsl Hs2]
      · iframe
      iapply xcp_c0 (inst := true) (m := m) hpm hcfg' hrip' h4'' hS hG4 hj hm $$ Hct Ht Hob Hsl Hw HT Hgl Hjs
        Q3 Q5 Q12 Q13 Q14 Q15 Hr K
    · rename_i hjn
      rw [h13] at hjn
      cases inst
      case true => exact absurd hjn (by decide)
      iapply xcp_c0 (inst := false) (m := m) hpm hcfg hrip h4' hS hG4 hj hm $$ Hct Ht Hob Hsl Hw HT Hgl Hjs
        Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  · rename_i hfl
    replace hrip : f .RIP = 0x4113c7#64 := by rw [hrip]; decide
    xstep Hc
    have hg3 : f .GPR = G0 := by first | rw [hgpr] | rw [hgpr, hg2]
    clear hgpr hg2
    xstep Hc
    have hg2 : f .GPR = G0 := by first | rw [hgpr] | rw [hgpr, hg3]
    clear hgpr hg3
    have h4' : (f .GPR)[4]! = S := by rw [hg2, h4]
    split at hrip
    · rename_i hjn
      rw [h13] at hjn
      cases inst
      case true => exact absurd hjn (by decide)
      ihave ⟨Hsl, Hw, HT⟩ := xcp_closeW $$ [HW Hrw H6 H1b0 A1 A2]
      · iframe
      iapply xcp_c0 (inst := false) (m := m) hpm hcfg hrip h4' hS hG4 hj hm $$ Hct Ht Hob Hsl Hw HT Hgl Hjs
        Q3 Q5 Q12 Q13 Q14 Q15 Hr K
    · rename_i hjn
      rw [h13] at hjn
      cases inst
      · exact absurd hjn (by decide)
      trace_state
      sorry

end SafeJIT.X86.Sep
