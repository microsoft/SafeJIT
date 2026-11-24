import SafeJIT.X86.Jit.XG.CompilePassF

/-! # `compile_pass`: from the final state to the return (`0x411963`)

`xcp_done`: the tail's view of the final state (`xcp_open`) is freed (`xcp_exit`) and the
frame rebuilt into `compile_pass_spec`'s postcondition `xcpQ`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [HG : HeapGS]

/-- `compile_pass_spec`'s postcondition (`S0` is the entry `rsp`, `m` the length of `nf`). -/
def xcpQ (p : Addr) (fi : FnInfo) (inst : Bool) (S0 lfp nfp : Addr) (lf : List (BitVec 64)) (m nj : Nat)
    (f' : Regs) : IP := iprop(
  jitOk (J := x86Jit) p fi (f' .GPR)[0]! ∗ ⌜inst = false → (f' .GPR)[0]! = 0⌝ ∗
  slots (S0 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) ∗
  rtWorld ∗ globalsInv ∗ joinSt nj ∗ mblock lfp (8 * lf.length) (wordsBytes lf) ∗
  ∃ nf' : List (BitVec 64), ⌜nf'.length = m⌝ ∗ mblock nfp (8 * nf'.length) (wordsBytes nf'))

/-- `compile_pass`'s frame: `N = 29915` free slots below `S`, the spills, the `struct J`, two
slots, the pushes. -/
theorem xcp_frame {S : Addr} :
    slots (S - BitVec.ofNat 64 (8 * 29915)) 29915 ∗ slots S 6 ∗ slots (S + 0x30#64) 55 ∗
      slots (S + 0x1e8#64) 2 ∗ slots (S + 552#64 - 48) 6 ⊣⊢
    slots (S + 552#64 - BitVec.ofNat 64 (8 * (jcW - 16))) (jcW - 16) := by
  have e0 : S + 552#64 - BitVec.ofNat 64 (8 * (jcW - 16)) = S - BitVec.ofNat 64 (8 * 29915) := by
    simp only [jcW]; bv_omega
  rw [e0, show jcW - 16 = 29915 + (6 + (55 + (2 + 6))) from rfl]
  have s1 := slots_split (a := S - BitVec.ofNat 64 (8 * 29915)) (b := S) 29915 (6 + (55 + (2 + 6))) (by bv_omega)
  have s2 := slots_split (a := S) (b := S + 0x30#64) 6 (55 + (2 + 6)) (by bv_omega)
  have s3 := slots_split (a := S + 0x30#64) (b := S + 0x1e8#64) 55 (2 + 6) (by bv_omega)
  have s4 := slots_split (a := S + 0x1e8#64) (b := S + 552#64 - 48) 2 6 (by bv_omega)
  refine ⟨?_, ?_⟩
  · iintro ⟨H1, H2, H3, H4, H5⟩
    iapply s1.2; iframe H1; iapply s2.2; iframe H2; iapply s3.2; iframe H3; iapply s4.2; iframe
  · iintro H
    ihave ⟨H1, H⟩ := s1.1 $$ H
    ihave ⟨H2, H⟩ := s2.1 $$ H
    ihave ⟨H3, H⟩ := s3.1 $$ H
    ihave ⟨H4, H5⟩ := s4.1 $$ H
    iframe

/-- The tail's view of the final state (`xcp_open`, without the world and the type feedback)
and the rest of the frame above `S`, with the contents the tail does not need forgotten. -/
def xcpT (e : XGEnv) (S : Addr) : IP := iprop(
  mblock e.lfp (8 * e.i.lf.length) (wordsBytes e.i.lf) ∗
  (∃ nf : List (BitVec 64), ⌜nf.length = e.fi.fc.len⌝ ∗ mblock e.nfp (8 * nf.length) (wordsBytes nf)) ∗
  xcpJ e.j ∗ ptsN e.j (.own 1) rwPerm 8 e.fp ∗
  (∃ b : Addr, ptsN (e.j + 8#64) (.own 1) rwPerm 8 b ∗ freeable b) ∗
  (∃ w : BitVec 32, ptsN (e.j + 16#64) (.own 1) rwPerm 4 w) ∗
  ptsN (e.j + 24#64) (.own 1) rwPerm 8 e.pmp ∗ (∃ n bs, mblock e.pmp n bs) ∗
  (∃ x : Addr, ptsN (e.j + 32#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  (∃ w : BitVec 32, ptsN (e.j + 316#64) (.own 1) rwPerm 4 w) ∗
  (∃ x : Addr, ptsN (e.j + 320#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  (∃ x : Addr, ptsN (e.j + 328#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  (∃ x : Addr, ptsN (e.j + 336#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  (∃ fl : BitVec 8, ptsN (e.j + 344#64) (.own 1) rwPerm 1 fl) ∗ ptsN (e.j + 352#64) (.own 1) rwPerm 8 e.lfp ∗
  ptsN (e.j + 360#64) (.own 1) rwPerm 8 e.nfp ∗ ptsN (e.j + 368#64) (.own 1) rwPerm 8 e.hdp ∗
  freeable e.hdp ∗
  (∃ x : Addr, ptsN (e.j + 384#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  (∃ x : Addr, ptsN (e.j + 392#64) (.own 1) rwPerm 8 x ∗ freeable x) ∗
  slots S 6 ∗ slots (S + 0x1e8#64) 2 ∗ anyBytes (e.j + 345#64) 7 ∗ anyBytes (e.j + 378#64) 2)

theorem xcp_openT {e : XGEnv} {s : Jit.JS} {S : Addr} :
    xgR e s ∗ slots S 6 ∗ slots (S + 0x1e8#64) 2 ∗ anyBytes (e.j + 345#64) 7 ∗ anyBytes (e.j + 378#64) 2 ⊢
      xjOs e.os ∗ bytesQ e.fi.fbP (.own 1) rwPerm e.i.fb ∗ xcpT e S := by
  iintro ⟨HR, H6, H1, A1, A2⟩
  ihave ⟨-, Hos, Hfb, Hlf, Hnf, HJ, Hfn, B8, B16, B24, Bpm, B32, B316, B320, B328, B336, Bf, B352, B360,
    B368, Fhd, V384, V392⟩ := xcp_open $$ HR
  unfold xcpT xjFailed
  iframe Hos Hfb Hlf Hnf HJ Hfn B8 B24 B32 B320 B328 B336 B352 B360 B368 Fhd V384 V392 H6 H1 A1 A2
  isplitl [B16]; · iexists _; iexact B16
  isplitl [Bpm]; · iexists _, _; iexact Bpm
  isplitl [B316]; · iexists _; iexact B316
  iexists _; iexact Bf

variable [SafeJIT.Holds free_spec.Stmt]

set_option maxHeartbeats 4000000 in
/-- `0x411963` (`r15 = R`) with the final state `xcp_open`ed → return with `xcpQ`. -/
theorem xcp_done {E : CoPset} {Φ : Byte → IP} {g : Regs} {e : XGEnv} {Gr0 : Vector (BitVec 64) 16}
    {S S0 ra : Addr} {dq : DFrac} {pm : Perm} {R : Addr} {inst : Bool} {nj m : Nat}
    (hpm : pm.r = true) (hcfg : Cfg g) (hrip : g .RIP = 0x411963#64) (h4 : (g .GPR)[4]! = S)
    (h15 : (g .GPR)[15]! = R) (hS : S0 = S + 552#64) (hG4 : Gr0[4]! = S0) (hj : e.j = S + 0x30#64)
    (hR : inst = false → R = 0) (hm : m = e.fi.fc.len) :
    ⊢ codeAt 0x411957#64 xcpTail -∗ textCode -∗ □ objAt e.fp (.fn e.fi) -∗ jitOk (J := x86Jit) e.fp e.fi R -∗
      slots (S - BitVec.ofNat 64 (8 * 29915)) 29915 -∗ rtWorld -∗ xcpT e S -∗
      globalsInv -∗ joinSt nj -∗
      ptsN (S0 - 48) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[14]! -∗ ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[15]! -∗
      bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f'⌝ -∗ xcpQ e.fp e.fi inst S0 e.lfp e.nfp e.i.lf m nj f' -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #Hob Hok Hsl Hw HT Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  unfold xcpT
  icases HT with ⟨Hlf, Hnf, HJ, Hfn, ⟨%b, B8, Fb⟩, ⟨%w16, B16⟩, B24, ⟨%npm, %bpm, Bpm⟩, ⟨%x32, B32, F32⟩,
    ⟨%w316, B316⟩, ⟨%x320, B320, F320⟩, ⟨%x328, B328, F328⟩, ⟨%x336, B336, F336⟩, ⟨%fl, B344⟩, B352, B360,
    B368, Fhd, ⟨%x384, B384, F384⟩, ⟨%x392, B392, F392⟩, H6, H1b0, A345, A377⟩
  ihave ⟨%os, %fb, -, Hos, Hfb, Hrw⟩ := xcp_rtW $$ Hob Hw
  unfold xjOs
  icases Hos with ⟨Ho1, Ho2, Ho3, HA⟩
  ihave Fpm := mblock_freeable $$ Bpm
  have hsl := slots_split_top (a := S - BitVec.ofNat 64 (8 * 29915)) (b := S - 8#64) (k := 29915) 1 (by omega)
    (by bv_omega)
  ihave ⟨Hsl, Hs8⟩ := hsl.1 $$ Hsl
  rw [show S - 8#64 = S - 8#64 from rfl]
  ihave B24 := xcp_mv (b := S + 0x48#64) (by rw [hj]; bv_omega) $$ B24
  ihave B368 := xcp_mv (b := S + 0x1a0#64) (by rw [hj]; bv_omega) $$ B368
  ihave B8 := xcp_mv (b := S + 0x38#64) (by rw [hj]; bv_omega) $$ B8
  ihave B32 := xcp_mv (b := S + 0x50#64) (by rw [hj]; bv_omega) $$ B32
  ihave B320 := xcp_mv (b := S + 0x170#64) (by rw [hj]; bv_omega) $$ B320
  ihave B328 := xcp_mv (b := S + 0x178#64) (by rw [hj]; bv_omega) $$ B328
  ihave B336 := xcp_mv (b := S + 0x180#64) (by rw [hj]; bv_omega) $$ B336
  ihave B384 := xcp_mv (b := S + 0x1b0#64) (by rw [hj]; bv_omega) $$ B384
  ihave B392 := xcp_mv (b := S + 0x1b8#64) (by rw [hj]; bv_omega) $$ B392
  iapply xcp_exit (S := S) (S0 := S0) (R := R) hpm hcfg hrip h4 h15 hS hG4 $$ Hc Ht HA Hs8 B24 Fpm B368 Fhd
    B8 Fb B32 F32 B320 F320 B328 F328 B336 F336 B384 F384 B392 F392 Q3 Q5 Q12 Q13 Q14 Q15 Hr
  iintro %f' %⟨hret, h0⟩ HA Hs8 B24 B368 B8 B32 B320 B328 B336 B384 B392 Hpu Hr
  iapply K $$ %f' %hret [-Hr] Hr
  unfold xcpQ
  rw [h0]
  iframe Hok Hgl Hjs Hlf
  isplitr; · ipureintro; exact hR
  isplitl [Hsl Hs8 H6 H1b0 HJ A345 A377 Hfn B8 B16 B24 B32 B316 B320 B328 B336 B344 B352 B360 B368 B384 B392 Hpu]
  · rw [hS]
    iapply xcp_frame.1
    iframe H6 H1b0 Hpu
    isplitl [Hsl Hs8]
    · iapply (slots_split_top (a := S - BitVec.ofNat 64 (8 * 29915)) (b := S - 8#64) (k := 29915) 1
        (by omega) (by bv_omega)).2
      iframe
    rw [← hj]
    ihave B24 := xcp_mv (b := e.j + 24#64) (by rw [hj]; bv_omega) $$ B24
    ihave B368 := xcp_mv (b := e.j + 368#64) (by rw [hj]; bv_omega) $$ B368
    ihave B8 := xcp_mv (b := e.j + 8#64) (by rw [hj]; bv_omega) $$ B8
    ihave B32 := xcp_mv (b := e.j + 32#64) (by rw [hj]; bv_omega) $$ B32
    ihave B320 := xcp_mv (b := e.j + 320#64) (by rw [hj]; bv_omega) $$ B320
    ihave B328 := xcp_mv (b := e.j + 328#64) (by rw [hj]; bv_omega) $$ B328
    ihave B336 := xcp_mv (b := e.j + 336#64) (by rw [hj]; bv_omega) $$ B336
    ihave B384 := xcp_mv (b := e.j + 384#64) (by rw [hj]; bv_omega) $$ B384
    ihave B392 := xcp_mv (b := e.j + 392#64) (by rw [hj]; bv_omega) $$ B392
    iapply xcp_jslots
    iframe HJ A345 A377
    ihave Hfn := xcp_pts_any $$ Hfn
    ihave B8 := xcp_pts_any $$ B8
    ihave B16 := xcp_pts_any $$ B16
    ihave B24 := xcp_pts_any $$ B24
    ihave B32 := xcp_pts_any $$ B32
    ihave B316 := xcp_pts_any $$ B316
    ihave B320 := xcp_pts_any $$ B320
    ihave B328 := xcp_pts_any $$ B328
    ihave B336 := xcp_pts_any $$ B336
    ihave B344 := xcp_pts_any $$ B344
    ihave B352 := xcp_pts_any $$ B352
    ihave B360 := xcp_pts_any $$ B360
    ihave B368 := xcp_pts_any $$ B368
    ihave B384 := xcp_pts_any $$ B384
    ihave B392 := xcp_pts_any $$ B392
    iframe
  isplitl [Hrw Ho1 Ho2 Ho3 HA Hfb]
  · iapply Hrw $$ [Ho1 Ho2 Ho3 HA] Hfb
    iframe
  icases Hnf with ⟨%nf, %hnf, Hnf⟩
  iexists nf; iframe Hnf; ipureintro; rw [hnf, hm]


set_option maxHeartbeats 4000000 in
/-- `0x411960` (`xor %r15d,%r15d`, the `NULL` result) → `xcp_done`. -/
theorem xcp_c0 {E : CoPset} {Φ : Byte → IP} {g : Regs} {e : XGEnv} {Gr0 : Vector (BitVec 64) 16}
    {S S0 ra : Addr} {dq : DFrac} {pm : Perm} {inst : Bool} {nj m : Nat}
    (hpm : pm.r = true) (hcfg : Cfg g) (hrip : g .RIP = 0x411960#64) (h4 : (g .GPR)[4]! = S)
    (hS : S0 = S + 552#64) (hG4 : Gr0[4]! = S0) (hj : e.j = S + 0x30#64) (hm : m = e.fi.fc.len) :
    ⊢ codeAt 0x411957#64 xcpTail -∗ textCode -∗ □ objAt e.fp (.fn e.fi) -∗
      slots (S - BitVec.ofNat 64 (8 * 29915)) 29915 -∗ rtWorld -∗ xcpT e S -∗
      globalsInv -∗ joinSt nj -∗
      ptsN (S0 - 48) (.own 1) rwPerm 8 Gr0[3]! -∗ ptsN (S0 - 40) (.own 1) rwPerm 8 Gr0[5]! -∗
      ptsN (S0 - 32) (.own 1) rwPerm 8 Gr0[12]! -∗ ptsN (S0 - 24) (.own 1) rwPerm 8 Gr0[13]! -∗
      ptsN (S0 - 16) (.own 1) rwPerm 8 Gr0[14]! -∗ ptsN (S0 - 8) (.own 1) rwPerm 8 Gr0[15]! -∗
      bytesQ S0 dq pm (qword ra) -∗
      (∀ f', ⌜XRet Gr0 S0 ra f'⌝ -∗ xcpQ e.fp e.fi inst S0 e.lfp e.nfp e.i.lf m nj f' -∗
        bytesQ S0 dq pm (qword ra) -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc #Ht #Hob Hsl Hw HT Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  generalize hG : g .GPR = G0 at *
  xstep Hc
  iapply xcp_done (R := 0) (inst := inst) hpm hcfg hrip (by rw [hgpr]; xcps; exact h4) (by rw [hgpr]; xcps; rfl)
    hS hG4 hj (fun _ => rfl) hm $$ Hc Ht Hob [] Hsl Hw HT Hgl Hjs Q3 Q5 Q12 Q13 Q14 Q15 Hr K
  unfold jitOk; ileft; ipureintro; rfl

end SafeJIT.X86.Sep.XCp
