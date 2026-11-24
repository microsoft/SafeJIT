import SafeJIT.X86.Jit.XG.CompilePassD
import SafeJIT.X86.BridgeMemAluSib6

/-! # `compile_pass`: the tail (`0x4117d1`): failed? install? the debugging output, return -/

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

theorem xcp_closeW {e : XGEnv} {N : Nat} {S : Addr} {s : Jit.JS} :
    xgW e N S s ∗ (∀ os', xjOs os' -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ rtWorld) ∗
      slots S 6 ∗ slots (S + 0x1e8#64) 2 ∗ anyBytes (e.j + 345#64) 7 ∗ anyBytes (e.j + 378#64) 2 ⊢
    slots (S - BitVec.ofNat 64 (8 * N)) N ∗ rtWorld ∗ xcpT e S := by
  iintro ⟨HW, Hrw, H6, H1, A1, A2⟩
  unfold xgW
  icases HW with ⟨-, Hs, HR⟩
  ihave ⟨Hos, Hfb, HT⟩ := xcp_openT $$ [HR H6 H1 A1 A2]
  · iframe
  iframe Hs HT
  iapply Hrw $$ Hos Hfb

theorem xcp_wbuf {e : XGEnv} {n : Nat} {sp : Addr} {s : Jit.JS} :
    xgW e n sp s ⊢ ⌜s.buf.length < 2 ^ 29⌝ ∗ xgW e n sp s := by
  unfold xgW xgR xjSt xjBuf
  iintro ⟨%h, Hs, Hos, ⟨%hfx, ⟨%b, %cap, %⟨hc, hbl⟩, B8, B16, B20, Bg⟩, Hrest⟩, Hfn, HL, Hfb, HV, %ht⟩
  isplitr; · ipureintro; exact hbl
  isplitr; · ipureintro; exact h
  iframe Hs Hos Hfn HL Hfb HV
  isplitl [B8 B16 B20 Bg Hrest]
  · isplitr; · ipureintro; exact hfx
    iframe Hrest
    iexists b, cap; iframe; ipureintro; exact ⟨hc, hbl⟩
  · ipureintro; exact ht

theorem xcp_gPΦ {e : XGEnv} {Φ : Byte → IP} : gP e Φ ⊢ Φ 1 := by
  unfold gP; iintro ⟨-, #H, -⟩; iexact H

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem xcp_tl {E : CoPset} {Φ : Byte → IP} {g : Regs} {e : XGEnv} {Gr0 : Vector (BitVec 64) 16}
    {S S0 ra : Addr} {dq : DFrac} {pm : Perm} {inst : Bool} {nj m : Nat} {Ee : Addr} {ob : List Byte}
    (hpm : pm.r = true) (hcfg : Cfg g) (hrip : g .RIP = 0x4117d1#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = e.fp) (h12 : (g .GPR)[12]! = e.j)
    (h13 : (g .GPR)[13]!.setWidth 8 = if inst then 1#8 else 0#8)
    (hS : S0 = S + 552#64) (hG4 : Gr0[4]! = S0) (hj : e.j = S + 0x30#64) (hm : m = e.fi.fc.len)
    (hal : S.toNat % 16 = 0) (hnj : nj ≤ 1000) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ codeAt 0x411957#64 xcpTail -∗ gP e Φ -∗ □ vmRo Ee ob -∗
      □ objAt e.fp (.fn e.fi) -∗ xgW e 29915 S (Jit.compile e.i) -∗
      (∀ os', xjOs os' -∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb -∗ rtWorld) -∗
      slots S 6 -∗ slots (S + 0x1e8#64) 2 -∗ anyBytes (e.j + 345#64) 7 -∗ anyBytes (e.j + 378#64) 2 -∗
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
  -- cmpb $0x0,0x188(%rsp); jne 0x411957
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
    replace hrip : f .RIP = 0x411957#64 := by rw [hrip]; decide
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
      have hs := slots_split_top (a := S - BitVec.ofNat 64 (8 * 29915)) (b := S - 2056#64) (k := 29915) 257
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
    replace hrip : f .RIP = 0x4117df#64 := by rw [hrip]; decide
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
      have hfl' : (Jit.compile e.i).failed = false := by simpa using hfl
      -- mov %r12,%rdi; call install_code
      xstep Hc
      have e1 : f .GPR = G0.set! 7 e.j := by first | rw [hgpr, hg2, h12] | rw [hgpr, h12]
      clear hgpr hg2
      generalize hG1 : f .GPR = G1 at *
      rw [show (29915 : Nat) = 29914 + 1 from rfl]
      ihave ⟨⟨%w0, P0⟩, HW⟩ := xgW_call $$ HW
      rw [ptsN_eq_bytes 8 (S - 8) w0]
      obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x4117f0#64 := ⟨_, rfl⟩
      have hs1 : G1[4]! - 8 = S - 8 := by rw [e1]; xcps; rw [h4]
      xstep Hc with P0 writes (bytesOf 8 ra1)
      all_goals try (rw [hs1])
      all_goals try (subst hra1; mside)
      rw [bytesOf_qword ra1]
      have h4d : (f .GPR)[4]! = S - 8 := by rw [hgpr]; xcps; exact hs1
      have hce : XGC e f &install_code#64 :=
        ⟨hcfg, hrip, by rw [h4d]; bv_omega, by rw [hgpr, e1]; xcps⟩
      ihave ⟨%hbl, HW⟩ := xcp_wbuf $$ HW
      have HS := install_code_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (e := e)
        (n := 29914) (f := f) (s := Jit.compile e.i) hce (by omega) rfl rfl rfl hfl' (by omega)
      rw [h4d] at HS
      iapply HS $$ HP HW P0
      iintro %f2 %hret ⟨Hok, #Hxo, %os', HW⟩ P0
      have hr4 : (f2 .GPR)[4]! = S := by rw [hret.2.2.1]; bv_omega
      have hr5 : (f2 .GPR)[5]! = e.fp := by
        rw [hret.2.2.2 5 (by decide), hgpr, e1]; xcps; exact h5
      ihave HW := xgW_ret (c := S) (by omega) $$ [P0 HW]
      · iframe
      rw [show (29914 + 1 : Nat) = 29915 from rfl]
      unfold xgW
      icases HW with ⟨-, Hsl, HR⟩
      ihave ⟨-, Hos, Hfb, Hlf, Hnf, HJ, Hfn, B8, B16, B24, Bpm, B32, B316, B320, B328, B336, Bf, B352,
        B360, B368, Fhd, V384, V392⟩ := xcp_open $$ HR
      ihave Hw := Hrw $$ Hos Hfb
      ihave #HΦ := xcp_gPΦ $$ HP
      ihave Dfn := xcp_mv (b := S + 0x30#64) (by rw [← hj]) $$ Hfn
      ihave D16 := xcp_mv (b := S + 0x40#64) (by simp only [hj]; bv_omega) $$ B16
      ihave D24 := xcp_mv (b := S + 0x48#64) (by simp only [hj]; bv_omega) $$ B24
      ihave D316 := xcp_mv (b := S + 0x16c#64) (by simp only [hj]; bv_omega) $$ B316
      iapply xcp_dbg (pm := e.pm) (i := e.i) (K := 29915) (nj := nj) (R := (f2 .GPR)[0]!) hret.1
        (by rw [hret.2.1, hra1]) hr4 hr5 rfl hal (by omega) (by simp only [diWx, tsWx]; omega) (by omega)
        e.hfc hfl' hbl $$ Hrt HΦ Hvm Hob Hxo Bpm [H6 Dfn D16 D24 D316] Hsl Hw Hgl Hjs
      · unfold xcpDbgFr; iframe
      iintro %g' %⟨hcfg', hrip', h4'⟩ Bpm Dfr Hsl Hw Hgl Hjs
      unfold xcpDbgFr
      icases Dfr with ⟨H6, Dfn, D16, D24, D316⟩
      ihave Hfn := xcp_mv (b := e.j) (by rw [← hj]) $$ Dfn
      ihave B16 := xcp_mv (b := e.j + 16#64) (by simp only [hj]; bv_omega) $$ D16
      ihave B24 := xcp_mv (b := e.j + 24#64) (by simp only [hj]; bv_omega) $$ D24
      ihave B316 := xcp_mv (b := e.j + 316#64) (by simp only [hj]; bv_omega) $$ D316
      ihave HT : xcpT e S $$ [Hlf Hnf HJ Hfn B8 B16 B24 Bpm B32 B316 B320 B328 B336 Bf B352 B360 B368 Fhd
          V384 V392 H6 H1b0 A1 A2]
      · unfold xcpT xjFailed
        iframe Hlf Hnf HJ Hfn B8 B24 B32 B320 B328 B336 B352 B360 B368 Fhd V384 V392 H6 H1b0 A1 A2
        isplitl [B16]; · iexists _; iexact B16
        isplitl [Bpm]; · iexists _, _; iexact Bpm
        isplitl [B316]; · iexists _; iexact B316
        iexists _; iexact Bf
      rcases hrip' with ⟨hrip', h15'⟩ | hrip'
      · iapply xcp_done (R := (f2 .GPR)[0]!) (inst := true) (m := m) hpm hcfg' hrip' h4' h15' hS hG4 hj
          (fun h => absurd h (by decide)) hm $$ Hct Ht Hob Hok Hsl Hw HT Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K
      · iapply xcp_c0 (inst := true) (m := m) hpm hcfg' hrip' h4' hS hG4 hj hm $$ Hct Ht Hob Hsl Hw HT Hgl Hjs
          Q3 Q5 Q12 Q13 Q14 Q15 Hr K

end SafeJIT.X86.Sep.XCp
