/-
`install_code`, `0x40bbad`–`0x40bbff`: allocate the `JitCode` and its `pc_map`, and copy
`j->pc_map` into it.
-/
import SafeJIT.X86.Jit.XG.InstallCodeLoop
import SafeJIT.X86.Jit.XG.InstallCodeS1

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]
variable [SafeJIT.Holds xmalloc_spec.Stmt]

macro "xict" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

set_option maxHeartbeats 8000000 in
theorem xic_s3 {E : CoPset} {Φ : Byte → IP} {g : Regs} {S j fp pmp v : Addr} {N M : Nat}
    {ws : List (BitVec 32)} {os : OS} {pm : Perm} {x : BitVec 32}
    (hcfg : Cfg g) (hrip : g .RIP = 0x40bbad#64) (h4 : (g .GPR)[4]! = S) (h3 : (g .GPR)[3]! = j)
    (h12 : (g .GPR)[12]! = v) (hws : ws.length = N) (hN : N ≤ 65535) (hpm : pm.r = true) :
    ⊢ codeAt 0x40bb40#64 xicCode -∗ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗
      ptsN (fp + 40#64) .discard rwPerm 4 (BitVec.ofNat 32 N) -∗
      ptsN j (.own 1) rwPerm 8 fp -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 x -∗
      ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ mblock pmp M (xjI32 ws) -∗
      slots (S - 136) 16 -∗ slots (S - 8) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
      (∀ g' R PA, ⌜Cfg g' ∧ g' .RIP = 0x40bbff#64 ∧ (g' .GPR)[4]! = S ∧ (g' .GPR)[13]! = R ∧
          (g' .GPR)[14]! = (g .GPR)[14]! ∧ (g' .GPR)[15]! = (g .GPR)[15]! ∧ R.toNat % 8 = 0 ∧
          PA.toNat % 4 = 0⌝ -∗
        ptsN R (.own 1) rwPerm 8 v -∗ ptsN (R + 16#64) (.own 1) rwPerm 8 PA -∗
        bytesAt PA rwPerm (xjI32 ws) -∗
        ptsN j (.own 1) rwPerm 8 fp -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 x -∗
        ptsN (j + 24#64) (.own 1) rwPerm 8 pmp -∗ mblock pmp M (xjI32 ws) -∗
        slots (S - 136) 16 -∗ slots (S - 8) 1 -∗ osIs os -∗ stdStreams os -∗ errno -∗ allocInv -∗
        WP (AExpr.run g') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #Hrt #HΦ #Hl Hj H16 H24 Hp Hm Hr Hos Hst Her HA K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  have r4 : (f .GPR)[4]! = S := by xicr; exact h4
  have q7 : (f .GPR)[7]! = 32#64 := by xicr
  clear hzf hsf hpf hcf hof hzmm
  have hgprA := hgpr
  generalize hG1 : f .GPR = G1 at *
  ihave ⟨⟨%w8, HW⟩, -⟩ := slots_succ.1 $$ Hr
  rw [ptsN_eq_bytes 8 (S - 8) w8]
  obtain ⟨ra1, hra1⟩ : ∃ v : BitVec 64, v = 0x40bbb7#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra1)
  all_goals try (rw [r4])
  all_goals try (subst hra1; mside)
  rw [bytesOf_qword ra1]
  have k4 : (f .GPR)[4]! = S - 8 := by xicr; rw [r4]
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra1) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]) rfl hpm
  rw [k4, show S - 8 - 128 = S - 136 by bv_omega] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  have k7 : (f .GPR)[7]! = 32#64 := by xicr; exact q7
  rw [k7, xic_xm32]
  iintro %f2 %⟨hc2, hr2, h42, hk2⟩ ⟨HR, HA, Hm, Hos, Hst, Her⟩ HW
  ihave ⟨%hR, HR⟩ := xic_mb_open $$ HR
  ihave ⟨HR0, HR8, HR16, HR24⟩ := xic_split32 $$ HR
  obtain ⟨R, hR0⟩ : ∃ R, (f2 .GPR)[0]! = R := ⟨_, rfl⟩
  rw [hR0] at hR
  rw [hR0]
  have cs : ∀ i ∈ calleeSaved, (f2 .GPR)[i]! = G1[i]! := by
    intro i hi; rw [hk2 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xict
  have s3 : (f2 .GPR)[3]! = j := by rw [cs 3 (by decide), hgprA]; xict; exact h3
  have s12 : (f2 .GPR)[12]! = v := by rw [cs 12 (by decide), hgprA]; xict; exact h12
  have s14 : (f2 .GPR)[14]! = G0[14]! := by rw [cs 14 (by decide), hgprA]; xict
  have s15 : (f2 .GPR)[15]! = G0[15]! := by rw [cs 15 (by decide), hgprA]; xict
  have s4 : (f2 .GPR)[4]! = S := by rw [h42]; bv_omega
  rw [hra1] at hr2
  clear cs hk2 h42 hgpr hgprA hcfg hrip k4 k7 M hra1 q7 r4
  rw [ptsN_eq_bytes 8 R 0]
  xstep Hc with HR0 writes (bytesOf 8 v)
  all_goals try (rw [hR0])
  all_goals try (rw [s12])
  all_goals try mside
  xstep Hc
  have u0 : (f .GPR)[0]! = R := by xicr; exact hR0
  rw [ptsN_eq_bytes 8 (R + 8#64) 0]
  xstep Hc with HR8 writes (bytesOf 8 ((f .GPR)[5]!))
  all_goals try (rw [u0])
  all_goals try (rw [hR0])
  all_goals try mside
  have u3 : (f .GPR)[3]! = j := by xicr; exact s3
  rw [ptsN_eq_bytes 4 (j + 16#64) x]
  xstep Hc with H16 (v := x)
  all_goals try (rw [u3])
  all_goals try (rw [s3])
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (j + 16#64) x]
  have v13 : (f .GPR)[13]! = R := by xicr; exact hR0
  rw [ptsN_eq_bytes 4 (R + 24#64) 0]
  xstep Hc with HR24 writes (bytesOf 4 (gpr32 f 0))
  all_goals try (rw [v13])
  all_goals try (rw [hR0])
  all_goals try pside
  iclear HR24 HR8
  have v3 : (f .GPR)[3]! = j := by xicr; exact s3
  rw [ptsN_eq_bytes 8 j fp]
  xstep Hc with Hj (v := fp)
  all_goals try (rw [v3])
  all_goals try (rw [s3])
  all_goals try mside
  rw [← ptsN_eq_bytes 8 j fp]
  have v0 : (f .GPR)[0]! = fp := by xicr
  rw [ptsN_eq_bytes 4 (fp + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc with Hl (v := BitVec.ofNat 32 N)
  all_goals try (rw [v0]; pside)
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (fp + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc
  have w4 : (f .GPR)[4]! = S := by xicr; exact s4
  have w7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * N) := by xicr; exact xic_rdi4 N hN
  have w3 : (f .GPR)[3]! = j := by xicr; exact s3
  have w13 : (f .GPR)[13]! = R := by xicr; exact hR0
  have w14 : (f .GPR)[14]! = G0[14]! := by xicr; exact s14
  have w15 : (f .GPR)[15]! = G0[15]! := by xicr; exact s15
  clear hzf hsf hpf hcf hof hzmm
  have hgprB := hgpr
  generalize hG3 : f .GPR = G3 at *
  rw [← bytesOf_qword ra1]
  obtain ⟨ra2, hra2⟩ : ∃ v : BitVec 64, v = 0x40bbd8#64 := ⟨_, rfl⟩
  xstep Hc with HW writes (bytesOf 8 ra2)
  all_goals try (rw [w4])
  all_goals try (subst hra2; mside)
  rw [bytesOf_qword ra2]
  have k4 : (f .GPR)[4]! = S - 8 := by xicr; rw [w4]
  have M := xmalloc_spec (E := E) (Φ := Φ) (ra := ra2) (dq' := .own 1) (pm' := rwPerm) (os := os) (pm := pm)
    hcfg (by rw [hrip]) rfl hpm
  rw [k4, show S - 8 - 128 = S - 136 by bv_omega] at M
  iapply M $$ Ht Hrt HΦ Hm Hos Hst Her HA HW
  have k7 : (f .GPR)[7]! = BitVec.ofNat 64 (4 * N) := by xicr; exact w7
  rw [k7]
  iintro %f3 %⟨hc3, hr3, h43, hk3⟩ ⟨HP, HA, Hm, Hos, Hst, Her⟩ HW
  obtain ⟨PA, hPA⟩ : ∃ a, (f3 .GPR)[0]! = a := ⟨_, rfl⟩
  rw [hPA]
  have cs : ∀ i ∈ calleeSaved, (f3 .GPR)[i]! = G3[i]! := by
    intro i hi; rw [hk3 i hi, hgpr]
    simp only [calleeSaved, List.mem_cons, List.mem_nil_iff, _root_.or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> xict
  have x3 := (cs 3 (by decide)).trans w3
  have x13 := (cs 13 (by decide)).trans w13
  have x14 := (cs 14 (by decide)).trans w14
  have x15 := (cs 15 (by decide)).trans w15
  have x4 : (f3 .GPR)[4]! = S := by rw [h43]; bv_omega
  rw [hra2] at hr3
  clear cs hk3 h43 hgpr hgprB hcfg hrip k4 k7 M hra2 w3 w4 w7 w13 w14 w15
  rw [ptsN_eq_bytes 8 j fp]
  xstep Hc with Hj (v := fp)
  all_goals try (rw [x3])
  all_goals try mside
  rw [← ptsN_eq_bytes 8 j fp]
  have y13 : (f .GPR)[13]! = R := by xicr; exact x13
  have y0 : (f .GPR)[0]! = PA := by xicr; exact hPA
  rw [ptsN_eq_bytes 8 (R + 16#64) 0]
  xstep Hc with HR16 writes (bytesOf 8 PA)
  all_goals try (rw [y13])
  all_goals try (rw [x13])
  all_goals try (rw [y0])
  all_goals try (rw [hPA])
  all_goals try mside
  have y6 : (f .GPR)[6]! = fp := by xicr
  rw [ptsN_eq_bytes 4 (fp + 40#64) (BitVec.ofNat 32 N)]
  xstep Hc with Hl (v := BitVec.ofNat 32 N)
  all_goals try (rw [y6]; pside)
  all_goals try pside
  rw [← ptsN_eq_bytes 4 (fp + 40#64) (BitVec.ofNat 32 N)]
  have e2 : gpr32 f 2 = BitVec.ofNat 32 N := by
    unfold gpr32; rw [hgpr]; xict
    apply BitVec.eq_of_toNat_eq; simp
  have z4 : (f .GPR)[4]! = S := by xicr; exact x4
  have z3 : (f .GPR)[3]! = j := by xicr; exact x3
  have z6 : (f .GPR)[6]! = fp := by xicr
  have z13 : (f .GPR)[13]! = R := by xicr; exact x13
  have z14 : (f .GPR)[14]! = G0[14]! := by xicr; exact x14
  have z15 : (f .GPR)[15]! = G0[15]! := by xicr; exact x15
  have z0 : (f .GPR)[0]! = PA := by xicr; exact hPA
  clear hzf hsf hpf hcf hof hzmm
  generalize hG5 : f .GPR = G5 at *
  xstep Hc
  xstep Hc
  rw [e2] at hrip
  have hF : f .GPR = G5 := hgpr
  rw [← bytesOf_qword, ← ptsN_eq_bytes 8 (S - 8) ra2]
  ihave HW := xic_ps $$ HW
  ihave HR0 := ptsN_of_bytes $$ HR0
  ihave HR16 := ptsN_of_bytes $$ HR16
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · rw [if_pos (by decide)] at hrip
    have hw0 : ws = [] := List.eq_nil_of_length_eq_zero hws
    subst hw0
    ihave ⟨%hP, -⟩ := xic_mb_open $$ HP
    ihave Hpe : bytesAt PA rwPerm (xjI32 []) $$ []
    · simp only [xjI32, List.flatMap_nil, bytesQ_nil]; iempintro
    iapply K $$ %f %R %PA %⟨hcfg, hrip, by rw [hF]; exact z4, by rw [hF]; exact z13, by rw [hF]; exact z14,
      by rw [hF]; exact z15, by omega, by omega⟩ HR0 HR16 Hpe Hj H16 H24 Hp Hm HW Hos Hst Her HA
  · rw [if_neg (xic_jle N hN0 hN)] at hrip
    rw [ptsN_eq_bytes 8 (j + 24#64) pmp]
    xstep Hc with H24 (v := pmp)
    all_goals try (rw [hF, z3])
    all_goals try (rw [z3])
    all_goals try mside
    rw [← ptsN_eq_bytes 8 (j + 24#64) pmp]
    xstep Hc
    xstep Hc
    have hxs : xmSize (BitVec.ofNat 64 (4 * N)) = 4 * N := by
      unfold xmSize; rw [if_neg]; · simp; omega
      intro e; have := congrArg BitVec.toNat e; simp at this; omega
    rw [hxs, show List.replicate (4 * N) (0 : Byte) = xjI32 (ws.take 0 ++ List.replicate (N - 0) 0) by
      simp only [List.take_zero, List.nil_append, Nat.sub_zero]; exact xic_zeros N]
    have gk : ∀ i, i ≠ 2 → i ≠ 7 → (f .GPR)[i]! = G5[i]! := by
      intro i h2 h7; rw [hgpr]; simp (disch := omega) only [vector_set!_getElem!_ne]
    iapply xic_loop hws hN N 0 f (by omega) hN0 hcfg hrip (by xicr) (by rw [gk 0 (by decide) (by decide)]; exact z0)
      (by xicr) (by rw [gk 6 (by decide) (by decide)]; exact z6) $$ Hc Hl Hp HP
    iintro %g' %⟨hc', hr', hk'⟩ Hp HP
    ihave ⟨%hP, HP⟩ := xic_mb_open $$ HP
    have gk' : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 7 → (g' .GPR)[i]! = G5[i]! := by
      intro i h1 h2 h7; rw [hk' i h1 h2, gk i h2 h7]
    iapply K $$ %g' %R %PA %⟨hc', hr', by rw [gk' 4 (by decide) (by decide) (by decide)]; exact z4,
      by rw [gk' 13 (by decide) (by decide) (by decide)]; exact z13,
      by rw [gk' 14 (by decide) (by decide) (by decide)]; exact z14,
      by rw [gk' 15 (by decide) (by decide) (by decide)]; exact z15, by omega, by omega⟩
      HR0 HR16 HP Hj H16 H24 Hp Hm HW Hos Hst Her HA

end SafeJIT.X86.Sep
