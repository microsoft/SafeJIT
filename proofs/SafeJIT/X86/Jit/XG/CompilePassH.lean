import SafeJIT.X86.Jit.XG.CompilePassM

/-! # `compile_pass`: the field stores and allocations (`0x411694` → `0x4117a0`) -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

section
variable [HG : HeapGS] [SafeJIT.Holds xmalloc_spec.Stmt] [SafeJIT.Holds memset_spec.Stmt]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 20000 in
/-- The field stores and allocations, `0x411694` → `0x4117a0`. -/
theorem xcp_a1 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S J p : Addr} {os : OS} {pm : Perm}
    {fi : FnInfo} (hcfg : Cfg g) (hrip : g .RIP = 0x411694#64) (h4 : (g .GPR)[4]! = S)
    (h5 : (g .GPR)[5]! = p) (hJ : J = S + 0x30#64) (h12 : (g .GPR)[12]! = J)
    (h3 : (g .GPR)[3]! = 1#64) (h14 : (g .GPR)[14]! = 8#64)
    (hl1 : 1 ≤ fi.fc.len) (hl2 : fi.fc.len ≤ 65535) (hms1 : 1 ≤ fi.fc.maxStack) (hms : fi.fc.maxStack ≤ 30001)
    (hnl : fi.fc.nlocals ≤ 65535) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗ □ fnRo p fi -∗
      slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      ptsN J (.own 1) rwPerm 8 0 -∗ ptsN (J + 24#64) (.own 1) rwPerm 8 0 -∗
      ptsN (J + 320#64) (.own 1) rwPerm 8 0 -∗ ptsN (J + 328#64) (.own 1) rwPerm 8 0 -∗
      ptsN (J + 336#64) (.own 1) rwPerm 8 0 -∗ ptsN (J + 352#64) (.own 1) rwPerm 8 0 -∗
      ptsN (J + 360#64) (.own 1) rwPerm 8 0 -∗ ptsN (J + 368#64) (.own 1) rwPerm 8 0 -∗
      ptsN (J + 376#64) (.own 1) rwPerm 1 0 -∗
      ptsN (J + 384#64) (.own 1) rwPerm 8 0 -∗ ptsN (J + 392#64) (.own 1) rwPerm 8 0 -∗
      (∀ g' pmp ps pq pl hdp pk pa, ⌜Cfg g' ∧ g' .RIP = 0x4117a0#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[5]! = p ∧
          (g' .GPR)[12]! = J ∧ (g' .GPR)[7]! = J ∧ (g' .GPR)[3]! = 0#64 ∧ (g' .GPR)[13]! = (g .GPR)[13]!⌝ -∗
        slots (S - 136#64) 16 -∗ slots (S - 8#64) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        ptsN J (.own 1) rwPerm 8 p -∗
        ptsN (J + 24#64) (.own 1) rwPerm 8 pmp -∗ mblock pmp (4 * fi.fc.len) (List.replicate (4 * fi.fc.len) 0) -∗
        ptsN (J + 320#64) (.own 1) rwPerm 8 ps -∗ mblock ps fi.fc.maxStack (List.replicate fi.fc.maxStack 0) -∗
        ptsN (J + 328#64) (.own 1) rwPerm 8 pq -∗
        mblock pq (4 * fi.fc.maxStack) (List.replicate (4 * fi.fc.maxStack) 0) -∗
        ptsN (J + 336#64) (.own 1) rwPerm 8 pl -∗
        mblock pl (max fi.fc.nlocals 1) (List.replicate (max fi.fc.nlocals 1) 0) -∗
        ptsN (J + 352#64) (.own 1) rwPerm 8 (g .GPR)[6]! -∗ ptsN (J + 360#64) (.own 1) rwPerm 8 (g .GPR)[2]! -∗
        ptsN (J + 368#64) (.own 1) rwPerm 8 hdp -∗
        mblock hdp (4 * fi.fc.len) (List.replicate (4 * fi.fc.len) 0xff) -∗
        ptsN (J + 376#64) (.own 1) rwPerm 1 1 -∗
        ptsN (J + 384#64) (.own 1) rwPerm 8 pk -∗
        mblock pk (max fi.fc.maxStack 1) (List.replicate (max fi.fc.maxStack 1) 0) -∗
        ptsN (J + 392#64) (.own 1) rwPerm 8 pa -∗
        mblock pa (8 * max fi.fc.maxStack 1) (List.replicate (8 * max fi.fc.maxStack 1) 0) -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #HC #HΦ #Hfn Hm Hr Hos Hst Her HA P0 P24 P320 P328 P336 P352 P360 P368 P376 P384 P392 K
  ihave #Hl := xjt_fnlen $$ Hfn
  ihave #Hms := xcp_fnms $$ Hfn
  ihave #Hnl := xcp_fnnl $$ Hfn
  generalize hG : g .GPR = G0 at *
  subst hJ
  -- movslq 0x28(%rbp),%rdi
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc with Hl (v := BitVec.ofNat 32 fi.fc.len)
  xside (rw [h5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  have a4 : (f .GPR)[4]! = S := by xk h4
  have a5 : (f .GPR)[5]! = p := by xk h5
  have a12 : (f .GPR)[12]! = S + 0x30#64 := by xk h12
  have a13 : (f .GPR)[13]! = G0[13]! := by xk rfl
  have a3 : (f .GPR)[3]! = 1#64 := by xk h3
  have a14 : (f .GPR)[14]! = 8#64 := by xk h14
  have a6 : (f .GPR)[6]! = G0[6]! := by xk rfl
  have a2 : (f .GPR)[2]! = G0[2]! := by xk rfl
  have a7 : (f .GPR)[7]! = BitVec.signExtend 64 (BitVec.ofNat 32 fi.fc.len) := by xreg
  clear hzf hsf hpf hcf hof hzmm
  generalize hG1 : f .GPR = G1 at *
  clear hgpr
  -- mov %rsi,0x190(%rsp); mov %rdx,0x198(%rsp)
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 352#64) 0]
  xstep Hc with P352 writes (bytesOf 8 G0[6]!)
  xside (rw [show G1[4]! + 400#64 = S + 0x30#64 + 352#64 by rw [a4, BitVec.add_assoc]; rfl])
  xside (rw [a6])
  xms
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 360#64) 0]
  xstep Hc with P360 writes (bytesOf 8 G0[2]!)
  xside (rw [show G1[4]! + 408#64 = S + 0x30#64 + 360#64 by rw [a4, BitVec.add_assoc]; rfl])
  xside (rw [a2])
  xms
  xstep Hc
  rw [ptsN_eq_bytes 8 (S + 0x30#64) 0]
  xstep Hc with P0 writes (bytesOf 8 p)
  xside (rw [show G1[4]! + 48#64 = S + 0x30#64 by rw [a4]])
  xside (rw [a5])
  xms
  rw [ptsN_eq_bytes 1 (S + 0x30#64 + 376#64) 0]
  xstep Hc with P376 writes (bytesOf 1 1#8)
  xside (rw [show G1[4]! + 424#64 = S + 0x30#64 + 376#64 by rw [a4, BitVec.add_assoc]; rfl])
  xms
  have b7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.len) := by xreg; rw [a7]; exact xcp_sh4 _ hl2
  have b4 : (f .GPR)[4]! = S := by xk a4
  have b5 : (f .GPR)[5]! = p := by xk a5
  have b12 : (f .GPR)[12]! = S + 0x30#64 := by xk a12
  have b13 : (f .GPR)[13]! = G0[13]! := by xk a13
  have b3 : (f .GPR)[3]! = 1#64 := by xk a3
  have b14 : (f .GPR)[14]! = 8#64 := by xk a14
  clear hzf hsf hpf hcf hof hzmm
  generalize hG2 : f .GPR = G2 at *
  clear hgpr
  -- call xmalloc (pc_map)
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra⟩ : ∃ v : BitVec 64, v = 0x4116be#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  xside (rw [show G2[4]! - 8 = S - 8#64 by rw [b4]; rfl])
  xmsr
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra1) (os := os) (pm := pm) (n := 4 * fi.fc.len)
    hcfg (by rw [hrip]) (by xreg; rw [b4]; exact xcp_e3 S) (by xreg; exact b7) (by omega) (by omega)
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hpmp Hm Hos Hst Her HA HW
  have c4 : (g1 .GPR)[4]! = S := by rw [h41]; exact xcp_e4 S
  have c5 : (g1 .GPR)[5]! = p := (hk1 5 (by decide)).trans (by xk b5)
  have c12 : (g1 .GPR)[12]! = S + 0x30#64 := (hk1 12 (by decide)).trans (by xk b12)
  have c13 : (g1 .GPR)[13]! = G0[13]! := (hk1 13 (by decide)).trans (by xk b13)
  have c3 : (g1 .GPR)[3]! = 1#64 := (hk1 3 (by decide)).trans (by xk b3)
  have c14 : (g1 .GPR)[14]! = 8#64 := (hk1 14 (by decide)).trans (by xk b14)
  subst hra
  clear hk1 h41 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG3 : g1 .GPR = G3 at *
  generalize hpmp : G3[0]! = pmp at *
  -- movslq 0x28(%rbp),%rdi; mov %rax,0x48(%rsp); shl $2,%rdi
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc with Hl (v := BitVec.ofNat 32 fi.fc.len)
  xside (rw [c5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 24#64) 0]
  xstep Hc with P24 writes (bytesOf 8 pmp)
  xside (rw [show G3[4]! + 72#64 = S + 0x30#64 + 24#64 by rw [c4, BitVec.add_assoc]; rfl])
  xside (rw [hpmp])
  xms
  xstep Hc
  have d7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * fi.fc.len) := by xreg; exact xcp_sh4 _ hl2
  have d4 : (f .GPR)[4]! = S := by xk c4
  have d5 : (f .GPR)[5]! = p := by xk c5
  have d12 : (f .GPR)[12]! = S + 0x30#64 := by xk c12
  have d13 : (f .GPR)[13]! = G0[13]! := by xk c13
  have d3 : (f .GPR)[3]! = 1#64 := by xk c3
  have d14 : (f .GPR)[14]! = 8#64 := by xk c14
  clear hzf hsf hpf hcf hof hzmm
  generalize hG4 : f .GPR = G4 at *
  clear hgpr
  -- call xmalloc (head)
  ihave ⟨%w8, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w8]
  obtain ⟨ra1, hra⟩ : ∃ v : BitVec 64, v = 0x4116d0#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  xside (rw [show G4[4]! - 8 = S - 8#64 by rw [d4]; rfl])
  xmsr
  have M := xjt_xm (E := E) (Φ := Φ) (S := S + 40#64) (ra := ra1) (os := os) (pm := pm) (n := 4 * fi.fc.len)
    hcfg (by rw [hrip]) (by xreg; rw [d4]; exact xcp_e3 S) (by xreg; exact d7) (by omega) (by omega)
  rw [xcp_e1, xcp_e2] at M
  iapply M $$ HC HΦ Hm Hos Hst Her HA HW
  iintro %g1 %⟨hc1, hr1, h41, hk1⟩ Hhd Hm Hos Hst Her HA HW
  have c4 : (g1 .GPR)[4]! = S := by rw [h41]; exact xcp_e4 S
  have c5 : (g1 .GPR)[5]! = p := (hk1 5 (by decide)).trans (by xk d5)
  have c12 : (g1 .GPR)[12]! = S + 0x30#64 := (hk1 12 (by decide)).trans (by xk d12)
  have c13 : (g1 .GPR)[13]! = G0[13]! := (hk1 13 (by decide)).trans (by xk d13)
  have c3 : (g1 .GPR)[3]! = 1#64 := (hk1 3 (by decide)).trans (by xk d3)
  have c14 : (g1 .GPR)[14]! = 8#64 := (hk1 14 (by decide)).trans (by xk d14)
  subst hra
  clear hk1 h41 hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm
  generalize hG5 : g1 .GPR = G5 at *
  generalize hhdp : G5[0]! = hdp at *
  -- movslq 0x28(%rbp),%rdx; mov $0xff,%esi; mov %rax,%rdi; mov %rax,0x1a0(%rsp); shl $2,%rdx
  rw [ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc with Hl (v := BitVec.ofNat 32 fi.fc.len)
  xside (rw [c5]; pside)
  rw [← ptsN_eq_bytes 4 (p + 40#64) (BitVec.ofNat 32 fi.fc.len)]
  xstep Hc
  xstep Hc
  rw [ptsN_eq_bytes 8 (S + 0x30#64 + 368#64) 0]
  xstep Hc with P368 writes (bytesOf 8 hdp)
  xside (rw [show G5[4]! + 416#64 = S + 0x30#64 + 368#64 by rw [c4, BitVec.add_assoc]; rfl])
  xside (rw [hhdp])
  xms
  xstep Hc
  have e2 : (f .GPR)[2]! = BitVec.ofNat 64 (4 * fi.fc.len) := by xreg; exact xcp_sh4 _ hl2
  have e6 : (f .GPR)[6]! = 255#64 := by xreg; try rfl
  have e7 : (f .GPR)[7]! = hdp := by xk hhdp
  have e4 : (f .GPR)[4]! = S := by xk c4
  have e5 : (f .GPR)[5]! = p := by xk c5
  have e12 : (f .GPR)[12]! = S + 0x30#64 := by xk c12
  have e13 : (f .GPR)[13]! = G0[13]! := by xk c13
  have e3 : (f .GPR)[3]! = 1#64 := by xk c3
  have e14 : (f .GPR)[14]! = 8#64 := by xk c14
  clear hzf hsf hpf hcf hof hzmm
  generalize hG6 : f .GPR = G6 at *
  clear hgpr
  -- call memset
  ihave ⟨%w9, HW⟩ : ∃ w : BitVec (8 * 8), ptsN (S - 8#64) (.own 1) rwPerm 8 w $$ [HW]
  · iexists _; iexact HW
  rw [ptsN_eq_bytes 8 (S - 8#64) w9]
  obtain ⟨ra2, hra⟩ : ∃ v : BitVec 64, v = 0x4116ed#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  xside (rw [show G6[4]! - 8 = S - 8#64 by rw [e4]; rfl])
  xmsr
  ihave #Ht := (@SafeJIT.X86.Sep.rtCtx_text G pm) $$ HC
  have M := xcp_ms (E := E) (Φ := Φ) (T := S - 8#64) (ra := ra2) (q := hdp) (n := 4 * fi.fc.len)
    (bs := List.replicate (4 * fi.fc.len) 0)
    hcfg (by rw [hrip]) (by xreg; rw [e4]; rfl) (by xk e7) (by xk e2) (by omega)
  iapply M $$ Ht Hhd HW
  iintro %g2 %⟨hc2, hr2, r1, r2, r7, r8, hg2⟩ Hhd HW
  have f6 : (f .GPR)[6]! = 255#64 := by xk e6
  rw [f6, show BitVec.extractLsb' 0 8 (255#64) = (0xff : Byte) from rfl]
  have c4 : (g2 .GPR)[4]! = S := by rw [hg2]; xjns; try exact xcp_e5 S
  have c5 : (g2 .GPR)[5]! = p := by rw [hg2]; xjns; xk e5
  have c12 : (g2 .GPR)[12]! = S + 0x30#64 := by rw [hg2]; xjns; xk e12
  have c13 : (g2 .GPR)[13]! = G0[13]! := by rw [hg2]; xjns; xk e13
  have c3 : (g2 .GPR)[3]! = 1#64 := by rw [hg2]; xjns; xk e3
  have c14 : (g2 .GPR)[14]! = 8#64 := by rw [hg2]; xjns; xk e14
  subst hra
  clear hcfg hrip hgpr M hzf hsf hpf hcf hof hzmm hg2 f6
  ihave Hr := slots_of_ptsN $$ HW
  iapply (xcp_a2 (S := S) (p := p) (R13 := G0[13]!) (fi := fi) (os := os) (pm := pm) (E := E) (Φ := Φ)
    hc2 hr2 c4 c5 c12 c13 c3 c14 hms1 hms hnl) $$ Hc HC HΦ Hfn Hm Hr Hos Hst Her HA P320 P328 P336
  iintro %g' %ps %pq %pl %⟨hc', hr', h4', h5', h12', h3', h14', h13'⟩ Hm Hr Hos Hst Her HA P320 Hps P328 Hpq P336 Hpl
  iapply (xcp_a3 (S := S) (p := p) (R13 := G0[13]!) (fi := fi) (os := os) (pm := pm) (E := E) (Φ := Φ)
    hc' hr' h4' h5' h12' h13' h3' h14' hms1 hms) $$ Hc HC HΦ Hfn Hm Hr Hos Hst Her HA P384 P392
  iintro %g'' %pk %pa %hp Hm Hr Hos Hst Her HA P384 Hpk P392 Hpa
  ihave P0 : ptsN (S + 0x30#64) (.own 1) rwPerm 8 p $$ [P0]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64) p]; iexact P0
  ihave P24 : ptsN (S + 0x30#64 + 24#64) (.own 1) rwPerm 8 pmp $$ [P24]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 24#64) pmp]; iexact P24
  ihave P352 : ptsN (S + 0x30#64 + 352#64) (.own 1) rwPerm 8 G0[6]! $$ [P352]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 352#64) G0[6]!]; iexact P352
  ihave P360 : ptsN (S + 0x30#64 + 360#64) (.own 1) rwPerm 8 G0[2]! $$ [P360]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 360#64) G0[2]!]; iexact P360
  ihave P368 : ptsN (S + 0x30#64 + 368#64) (.own 1) rwPerm 8 hdp $$ [P368]
  · rw [ptsN_eq_bytes 8 (S + 0x30#64 + 368#64) hdp]; iexact P368
  ihave P376 : ptsN (S + 0x30#64 + 376#64) (.own 1) rwPerm 1 1 $$ [P376]
  · rw [ptsN_eq_bytes 1 (S + 0x30#64 + 376#64) 1]; iexact P376
  iapply K $$ %g'' %pmp %ps %pq %pl %hdp %pk %pa %hp Hm Hr Hos Hst Her HA P0 P24 Hpmp P320 Hps P328 Hpq P336 Hpl
    P352 P360 P368 Hhd P376 P384 Hpk P392 Hpa

end

end SafeJIT.X86.Sep.XCp
