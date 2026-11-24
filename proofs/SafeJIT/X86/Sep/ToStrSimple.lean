import SafeJIT.X86.Sep.ToStrMk

/-! `to_string`'s simple cases: the constants, which write a fixed text into the local buffer
and join the common tail. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem ts_buf (a : Addr) : slots a 8 ⊢ ∃ B : List Byte, ⌜B.length = 64⌝ ∗ bytesAt a rwPerm B :=
  (slots_any 8 a).trans (by unfold anyBytes; exact .rfl)

section heap
variable [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The body's resources at RSP = `sp - 216`: the callees' words, the return-address slot of
the calls, the locals, the buffer, a pad, the world and the frame. -/
abbrev tsB (E : CoPset) (Φ : Byte → IP) (sp ra : Addr) (dq' : DFrac) (pm' : Perm)
    (Gr : Vector (BitVec 64) 16) (nj : Nat) : IP :=
  iprop(slots (sp - 1808) 198 ∗ slots (sp - 224) 1 ∗ slots (sp - 216) 12 ∗ slots (sp - 120) 8 ∗
    slots (sp - 56) 1 ∗ rtWorld ∗ joinSt nj ∗ tsFr E Φ sp ra dq' pm' Gr nj)

variable [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds libc_exit_spec.Stmt]
  [SafeJIT.Holds strlen_spec.Stmt] [SafeJIT.Holds malloc_spec.Stmt] [SafeJIT.Holds gc_add_spec.Stmt]

/-- The tail with any NUL-terminated text in the buffer. -/
theorem ts_fin {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs} {B : List Byte}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x4065b1#64)
    (h4 : (f .GPR)[4]! = sp - 216) (h5 : (f .GPR)[5]! = sp - 120)
    (hB : B.length = 64) (hz : ∃ i, i < 64 ∧ B.getD i 0 = 0) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ slots (sp - 1808) 198 -∗ slots (sp - 224) 1 -∗ slots (sp - 216) 12 -∗
      bytesAt (sp - 120) rwPerm B -∗ slots (sp - 56) 1 -∗ rtWorld -∗ joinSt nj -∗
      tsFr E Φ sp ra dq' pm' Gr nj -∗ WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  obtain ⟨cs, rest, h0, rfl⟩ := nul_split B (by rw [hB]; exact hz)
  exact ts_tail hpr' hsl hcfg hrip h4 h5 hB h0

set_option maxHeartbeats 4000000 in
/-- `true` (`0x406658`). -/
theorem ts_true {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x406658#64)
    (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  xstep Hc with Hb writes (tsPut B 0 4 0x65757274#32)
  all_goals try tsbside 0 [h4]
  xstep Hc
  xstep Hc with Hb writes (tsPut (tsPut B 0 4 0x65757274#32) 4 1 0#8)
  all_goals try tsbside 4 [h4, hB]
  xstep Hc
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h4]) (by simp only [tsPut_len, hB]; omega)
    ⟨4, by omega, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega)]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

set_option maxHeartbeats 4000000 in
/-- `false` (`0x406768`). -/
theorem ts_false {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x406768#64)
    (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a6 : (f .GPR)[6]! = 0x65#64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hb writes (tsPut B 0 4 0x736c6166#32)
  all_goals try tsbside 0 [a4]
  xstep Hc
  have b4 : (f .GPR)[4]! = sp - 216 := by tsrfact [a4]
  have b5 : (f .GPR)[5]! = sp - 120 := by tsrfact [a4]
  have b6 : (f .GPR)[6]! = 0x65#64 := by tsrfact [a6]
  clear hgpr
  generalize hG2 : f .GPR = G2 at *
  obtain ⟨w, hw⟩ : ∃ w : BitVec 16, w = G2[6]!.setWidth 16 := ⟨_, rfl⟩
  xstep Hc with Hb writes (tsPut (tsPut B 0 4 0x736c6166#32) 4 2 w)
  all_goals try (subst hw; tsbside 4 [b4, hB])
  xstep Hc
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [b4]) (by tsrfact [b5]) (by simp only [tsPut_len, hB]; omega)
    ⟨5, by omega, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega)]; rw [hw, b6]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

set_option maxHeartbeats 4000000 in
/-- `null` (`0x406788`). -/
theorem ts_null {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x406788#64)
    (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  xstep Hc with Hb writes (tsPut B 0 4 0x6c6c756e#32)
  all_goals try tsbside 0 [h4]
  xstep Hc
  xstep Hc with Hb writes (tsPut (tsPut B 0 4 0x6c6c756e#32) 4 1 0#8)
  all_goals try tsbside 4 [h4, hB]
  xstep Hc
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [h4]) (by tsrfact [h4]) (by simp only [tsPut_len, hB]; omega)
    ⟨4, by omega, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega)]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

set_option maxHeartbeats 4000000 in
/-- `undefined` (`0x406800`). -/
theorem ts_undef {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x406800#64)
    (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  xstep Hc
  xstep Hc
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h4]
  have a0 : (f .GPR)[0]! = 0x656e696665646e75#64 := by tsrfact []
  have a1 : (f .GPR)[1]! = 0x64#64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  xstep Hc with Hb writes (tsPut B 0 8 G1[0]!)
  all_goals try tsbside 0 [a4]
  obtain ⟨w, hw⟩ : ∃ w : BitVec 16, w = G1[1]!.setWidth 16 := ⟨_, rfl⟩
  xstep Hc with Hb writes (tsPut (tsPut B 0 8 G1[0]!) 8 2 w)
  all_goals try (subst hw; tsbside 8 [a4, hB])
  xstep Hc
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [a4]) (by tsrfact [a5]) (by simp only [tsPut_len, hB]; omega)
    ⟨9, by omega, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega)]; rw [hw, a1]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

set_option maxHeartbeats 4000000 in
/-- `"0"` (`0x406850`). -/
theorem ts_zero {E : CoPset} {Φ : Byte → IP} {sp ra : Addr} {dq' : DFrac} {pm' pm : Perm} {nj : Nat}
    {Gr : Vector (BitVec 64) 16} {f : Regs}
    (hpr' : pm'.r = true) (hsl : 8 * tsWx nj ≤ sp.toNat) (hcfg : Cfg f) (hrip : f .RIP = 0x406850#64)
    (h4 : (f .GPR)[4]! = sp - 216) :
    ⊢ □ rtCtx pm -∗ □ Φ 1 -∗ tsB E Φ sp ra dq' pm' Gr nj -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  generalize hG : f .GPR = G0 at *
  iintro #HC #HΦ ⟨Hs, Hr, Hl, Hb, Hz, HW, HJ, K⟩
  ihave #Hc := (show rtCtx pm ⊢ codeAt 0x406350#64 tsCode from
    (by unfold rtCtx; iintro ⟨-, #Ht, -⟩; iapply ts_code $$ Ht)) $$ HC
  ihave ⟨%B, %hB, Hb⟩ := ts_buf _ $$ Hb
  xstep Hc
  xstep Hc
  have a4 : (f .GPR)[4]! = sp - 216 := by tsrfact [h4]
  have a5 : (f .GPR)[5]! = sp - 120 := by tsrfact [h4]
  have a8 : (f .GPR)[8]! = 0x30#64 := by tsrfact []
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  obtain ⟨w, hw⟩ : ∃ w : BitVec 16, w = G1[8]!.setWidth 16 := ⟨_, rfl⟩
  xstep Hc with Hb writes (tsPut B 0 2 w)
  all_goals try (subst hw; tsbside 0 [a4])
  xstep Hc
  iapply ts_fin hpr' hsl hcfg hrip (by tsrfact [a4]) (by tsrfact [a5]) (by simp only [tsPut_len, hB]; omega)
    ⟨1, by omega, by rw [tsPut_getD (by simp only [tsPut_len, hB]; omega), if_pos (by omega)]; rw [hw, a8]; rfl⟩ $$
    HC HΦ Hs Hr Hl Hb Hz HW HJ K

end heap
end SafeJIT.X86.Sep
