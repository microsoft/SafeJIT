/-
`syntax_error` (at `0x401350`, `src/compiler.c`) in the separation logic: save the variadic
registers, then print `file:line: SyntaxError: `, the message and a newline, and `exit(1)`
(`serr_tail`).
-/
import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.CompErrTail

set_option linter.unusedSectionVars false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.vfprintf_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.fputc_spec.Stmt]
variable [SafeJIT.Holds SafeJIT.X86.Sep.libc_exit_spec.Stmt]

theorem bytesOf_16x (V : BitVec 128) :
    bytesOf 16 V = bytesOf 8 (V.extractLsb' 0 64) ++ bytesOf 8 (V.extractLsb' 64 64) := by
  simp only [bytesOf, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

/-- Two slots as 16 bytes (for a `movaps` store). -/
theorem xse_pair (a : Addr) : slots a 2 ⊢ ∃ ds : List Byte, ⌜ds.length = 16⌝ ∗ bytesAt a rwPerm ds := by
  iintro H
  ihave ⟨⟨%u, Hu⟩, H⟩ := slots_succ.1 $$ H
  ihave ⟨⟨%v, Hv⟩, -⟩ := slots_succ.1 $$ H
  iexists bytesOf 8 u ++ bytesOf 8 v
  isplitr; · ipureintro; simp
  iapply (bytesQ_append _ _ _).2
  rw [bytesOf_length, ← ptsN_eq_bytes, ← ptsN_eq_bytes]
  iframe Hu; iexact Hv

/-- A stored XMM register as two argument words. -/
theorem xse_xmm (a : Addr) (V : BitVec 128) :
    bytesAt a rwPerm (bytesOf 16 V) ⊢ argsAt a (.own 1) rwPerm [V.extractLsb' 0 64, V.extractLsb' 64 64] := by
  rw [bytesOf_16x]
  iintro H
  ihave ⟨H0, H1⟩ := (bytesQ_append _ _ _).1 $$ H
  rw [bytesOf_length]
  simp only [argsAt, ptsN_eq_bytes]
  iframe H0 H1

/-- The register save area: the unused word, the five saved registers and the XMM area. -/
theorem xse_rsa (sp w0 s1 s2 s3 s4 s5 : BitVec 64) (X : List (BitVec 64)) :
    ptsN (sp - 184) (.own 1) rwPerm 8 w0 ∗ bytesAt (sp - 176) rwPerm (bytesOf 8 s1) ∗
      bytesAt (sp - 168) rwPerm (bytesOf 8 s2) ∗ bytesAt (sp - 160) rwPerm (bytesOf 8 s3) ∗
      bytesAt (sp - 152) rwPerm (bytesOf 8 s4) ∗ bytesAt (sp - 144) rwPerm (bytesOf 8 s5) ∗
      argsAt (sp - 136) (.own 1) rwPerm X ⊢
    argsAt (sp - 184) (.own 1) rwPerm (w0 :: s1 :: s2 :: s3 :: s4 :: s5 :: X) := by
  simp only [argsAt, ptsN_eq_bytes]
  rw [show sp - 184 + 8 = sp - 176 by bv_omega, show sp - 176 + 8 = sp - 168 by bv_omega,
    show sp - 168 + 8 = sp - 160 by bv_omega, show sp - 160 + 8 = sp - 152 by bv_omega,
    show sp - 152 + 8 = sp - 144 by bv_omega, show sp - 144 + 8 = sp - 136 by bv_omega]

theorem xse_al {sp : Addr} (hal : sp.toNat % 16 = 8) (k : Nat) (hk : k % 16 = 8) : BitVec.extractLsb' 0 4 (sp - BitVec.ofNat 64 k) = 0#4 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, BitVec.toNat_sub, Nat.shiftRight_zero]
  omega

theorem xse_cons2 {a b : Addr} (hb : b = a + 16) (u v : BitVec 64) (Y : List (BitVec 64)) :
    argsAt a (.own 1) rwPerm [u, v] ∗ argsAt b (.own 1) rwPerm Y ⊢ argsAt a (.own 1) rwPerm (u :: v :: Y) := by
  subst hb
  simp only [argsAt]
  rw [show a + 8 + 8 = a + 16 by bv_omega]
  iintro ⟨⟨Hu, Hv, -⟩, HY⟩
  iframe Hu Hv HY

theorem xse_lo (z : BitVec 512) : (z.extractLsb' 0 128).extractLsb' 0 64 = z.extractLsb' 0 64 := by
  bv_decide

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm0, 0x50(%rsp)` (`0x401378`). -/
theorem xse_mv0 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x401378#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 136) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x40137d#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 136) (.own 1) rwPerm [(Z[0]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[0]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 80#64 = sp - 136 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[0]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 136 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 136) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm1, 0x60(%rsp)` (`0x40137d`). -/
theorem xse_mv1 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x40137d#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 120) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x401382#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 120) (.own 1) rwPerm [(Z[1]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[1]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 96#64 = sp - 120 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[1]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 120 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 120) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm2, 0x70(%rsp)` (`0x401382`). -/
theorem xse_mv2 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x401382#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 104) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x401387#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 104) (.own 1) rwPerm [(Z[2]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[2]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 112#64 = sp - 104 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[2]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 104 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 104) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm3, 0x80(%rsp)` (`0x401387`). -/
theorem xse_mv3 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x401387#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 88) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x40138f#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 88) (.own 1) rwPerm [(Z[3]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[3]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 128#64 = sp - 88 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[3]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 88 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 88) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm4, 0x90(%rsp)` (`0x40138f`). -/
theorem xse_mv4 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x40138f#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 72) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x401397#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 72) (.own 1) rwPerm [(Z[4]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[4]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 144#64 = sp - 72 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[4]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 72 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 72) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm5, 0xa0(%rsp)` (`0x401397`). -/
theorem xse_mv5 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x401397#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 56) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x40139f#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 56) (.own 1) rwPerm [(Z[5]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[5]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 160#64 = sp - 56 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[5]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 56 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 56) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm6, 0xb0(%rsp)` (`0x40139f`). -/
theorem xse_mv6 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x40139f#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 40) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x4013a7#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 40) (.own 1) rwPerm [(Z[6]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[6]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 176#64 = sp - 40 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[6]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 40 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 40) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

set_option maxHeartbeats 1000000 in
/-- `movaps %xmm7, 0xc0(%rsp)` (`0x4013a7`). -/
theorem xse_mv7 {E : CoPset} {Φ : Byte → IP} {f : Regs} {sp : Addr} {G1 : RegisterType Register.GPR}
    {Z : RegisterType Register.ZMM} {d : List Byte} (hcfg : Cfg f) (hrip : f .RIP = 0x4013a7#64)
    (hgpr : f .GPR = G1) (hzmm : f .ZMM = Z) (k4 : G1[4]! = sp - 216) (hal : sp.toNat % 16 = 8)
    (hd : d.length = 16) :
    ⊢ □ codeAt 0x401350#64 seCode -∗ bytesAt (sp - 24) rwPerm d -∗
      (∀ f' : Regs, ⌜Cfg f' ∧ f' .RIP = 0x4013af#64 ∧ f' .GPR = G1 ∧ f' .ZMM = Z⌝ -∗
        argsAt (sp - 24) (.own 1) rwPerm [(Z[7]!.extractLsb' 0 128).extractLsb' 0 64,
          (Z[7]!.extractLsb' 0 128).extractLsb' 64 64] -∗
        WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc B K
  have ax : G1[4]! + 192#64 = sp - 24 := by rw [k4]; bv_omega
  xstep Hc with B writes (bytesOf 16 (Z[7]!.extractLsb' 0 128))
  · rw [ax]; exact xse_al hal 24 (by decide)
  · rw [ax]; simpa using (huser 0 (by simp [hd])).canonical
  · rw [ax]; simpa using hdat.readable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax]; simpa using hdat.writable hfit rfl (n := 16) (off := 0) (by simp [hd])
  · rw [ax, hd]; exact writes_store _
  · rw [ax]; exact hdat.store (n := 16) (by simp [hd]) (by decide) _
  · simp [hd]
  ihave B := xse_xmm (sp - 24) _ $$ B
  iapply K $$ %f %⟨hcfg, hrip, hgpr, hzmm⟩ B

/-- The stored XMM registers as argument words. -/
def xseX (Z : RegisterType Register.ZMM) : List (BitVec 64) := ((Z[0]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[0]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[1]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[1]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[2]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[2]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[3]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[3]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[4]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[4]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[5]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[5]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[6]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[6]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[7]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[7]!.extractLsb' 0 128).extractLsb' 64 64 :: [])

theorem xse_toX (a : Addr) (Z : RegisterType Register.ZMM) :
    argsAt a (.own 1) rwPerm ((Z[0]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[0]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[1]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[1]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[2]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[2]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[3]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[3]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[4]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[4]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[5]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[5]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[6]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[6]!.extractLsb' 0 128).extractLsb' 64 64 :: (Z[7]!.extractLsb' 0 128).extractLsb' 0 64 :: (Z[7]!.extractLsb' 0 128).extractLsb' 64 64 :: []) ⊢ argsAt a (.own 1) rwPerm (xseX Z) := .rfl

set_option maxHeartbeats 16000000 in
spec_holds syntax_error_spec := by
  replace hrip : f .RIP = 0x401350#64 := hrip
  simp only [RsaOk] at hva
  have hpfr := hpf
  generalize hG : f .GPR = Gr at *
  generalize hsp : Gr[4]! = sp at *
  generalize hZ : f .ZMM = Z at *
  unfold cCtx rtCtx rtWorld
  iintro #HC HV Hs ⟨%os, Hos, HS, -, -, -, Hbn, Hd, -⟩ HB HSs HΦ
  icases HC with ⟨⟨%hpm, #Ht, #Hro, -⟩, %hc, ⟨%pq, %hpq, #HN⟩, -⟩
  obtain ⟨hfa, hfn0, hfn⟩ := hc
  ihave #Hc := se_code $$ Ht
  ihave #HF := xse_fmtRo $$ Hro
  ihave #HM := roImg_bytes xse_F_ro $$ Hro
  ihave ⟨HL, Hs⟩ := (slots_split (a := sp - 1792) (b := sp - 224) 196 28 (by bv_omega)).1 $$ Hs
  ihave ⟨Hs5, Hs⟩ := (slots_split (a := sp - 224) (b := sp - 184) 5 23 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w0, H0⟩, Hs⟩ := slots_succ.1 $$ Hs
  rw [show sp - 184 + 8 = sp - 176 by bv_omega]
  ihave ⟨Hr, Hs⟩ := (slots_split (a := sp - 176) (b := sp - 136) 5 17 (by bv_omega)).1 $$ Hs
  ihave ⟨Hx, Hs⟩ := (slots_split (a := sp - 136) (b := sp - 8) 16 1 (by bv_omega)).1 $$ Hs
  ihave ⟨⟨%w8, H8⟩, -⟩ := slots_succ.1 $$ Hs
  ihave ⟨⟨%r1, Hr1⟩, Hr⟩ := slots_succ.1 $$ Hr
  ihave ⟨⟨%r2, Hr2⟩, Hr⟩ := slots_succ.1 $$ Hr
  ihave ⟨⟨%r3, Hr3⟩, Hr⟩ := slots_succ.1 $$ Hr
  ihave ⟨⟨%r4, Hr4⟩, Hr⟩ := slots_succ.1 $$ Hr
  ihave ⟨⟨%r5, Hr5⟩, -⟩ := slots_succ.1 $$ Hr
  rw [show sp - 176 + 8 = sp - 168 by bv_omega, show sp - 168 + 8 = sp - 160 by bv_omega,
    show sp - 160 + 8 = sp - 152 by bv_omega, show sp - 152 + 8 = sp - 144 by bv_omega,
    ptsN_eq_bytes 8 (sp - 8) w8, ptsN_eq_bytes 8 (sp - 176) r1, ptsN_eq_bytes 8 (sp - 168) r2,
    ptsN_eq_bytes 8 (sp - 160) r3, ptsN_eq_bytes 8 (sp - 152) r4, ptsN_eq_bytes 8 (sp - 144) r5]
  have hs8 : Gr[4]! - 8 = sp - 8 := by rw [hsp]
  obtain ⟨b0, hb0⟩ : ∃ v : BitVec 64, v = Gr[3]! := ⟨_, rfl⟩
  xstep Hc with H8 writes (bytesOf 8 b0)
  all_goals try (rw [hs8])
  all_goals try (subst hb0; mside)
  xstep Hc
  xstep Hc
  have k4 : (f .GPR)[4]! = sp - 216 := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self, hs8]
    bv_omega
  have g6 : (f .GPR)[6]! = Gr[6]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g2 : (f .GPR)[2]! = Gr[2]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g1 : (f .GPR)[1]! = Gr[1]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g8 : (f .GPR)[8]! = Gr[8]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g9 : (f .GPR)[9]! = Gr[9]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g3 : (f .GPR)[3]! = Gr[7]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  have g0 : (f .GPR)[0]! = Gr[0]! := by
    rw [hgpr]; simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]
  clear hgpr
  generalize hG1 : f .GPR = G1 at *
  have as1 : G1[4]! + 40#64 = sp - 176 := by rw [k4]; bv_omega
  obtain ⟨s1, hs1⟩ : ∃ v : BitVec 64, v = G1[6]! := ⟨_, rfl⟩
  xstep Hc with Hr1 writes (bytesOf 8 s1)
  all_goals try (rw [as1])
  all_goals try (subst hs1; mside)
  have as2 : G1[4]! + 48#64 = sp - 168 := by rw [k4]; bv_omega
  obtain ⟨s2, hs2⟩ : ∃ v : BitVec 64, v = G1[2]! := ⟨_, rfl⟩
  xstep Hc with Hr2 writes (bytesOf 8 s2)
  all_goals try (rw [as2])
  all_goals try (subst hs2; mside)
  have as3 : G1[4]! + 56#64 = sp - 160 := by rw [k4]; bv_omega
  obtain ⟨s3, hs3⟩ : ∃ v : BitVec 64, v = G1[1]! := ⟨_, rfl⟩
  xstep Hc with Hr3 writes (bytesOf 8 s3)
  all_goals try (rw [as3])
  all_goals try (subst hs3; mside)
  have as4 : G1[4]! + 64#64 = sp - 152 := by rw [k4]; bv_omega
  obtain ⟨s4, hs4⟩ : ∃ v : BitVec 64, v = G1[8]! := ⟨_, rfl⟩
  xstep Hc with Hr4 writes (bytesOf 8 s4)
  all_goals try (rw [as4])
  all_goals try (subst hs4; mside)
  have as5 : G1[4]! + 72#64 = sp - 144 := by rw [k4]; bv_omega
  obtain ⟨s5, hs5⟩ : ∃ v : BitVec 64, v = G1[9]! := ⟨_, rfl⟩
  xstep Hc with Hr5 writes (bytesOf 8 s5)
  all_goals try (rw [as5])
  all_goals try (subst hs5; mside)
  have e0 := hgpr
  clear hgpr
  xstep Hc
  xstep Hc
  rw [g0] at hrip
  clear e0
  have h4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr, k4]
  have h3 : (f .GPR)[3]! = Gr[7]! := by rw [hgpr, g3]
  have hRg : ∀ (X : List (BitVec 64)), ∀ i, 1 ≤ i → i < 6 →
      (w0 :: s1 :: s2 :: s3 :: s4 :: s5 :: X).getD i 0 = Gr[[7, 6, 2, 1, 8, 9].getD i 0]! := by
    intro X i h1 h6
    obtain rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    · show s1 = Gr[6]!; rw [hs1, g6]
    · show s2 = Gr[2]!; rw [hs2, g2]
    · show s3 = Gr[1]!; rw [hs3, g1]
    · show s4 = Gr[8]!; rw [hs4, g8]
    · show s5 = Gr[9]!; rw [hs5, g9]
  by_cases hal0 : Gr[0]!.setWidth 8 = 0
  · rw [if_pos (by rw [hal0]; decide)] at hrip
    ihave ⟨%X, %hX, HX⟩ := xse_slots_args 16 (sp - 136) $$ Hx
    have hR : (w0 :: s1 :: s2 :: s3 :: s4 :: s5 :: X).length = 22 := by simp [hX]
    ihave HR := xse_rsa sp w0 s1 s2 s3 s4 s5 X $$ [H0 Hr1 Hr2 Hr3 Hr4 Hr5 HX]
    · iframe H0 Hr1 Hr2 Hr3 Hr4 Hr5 HX
    have T := serr_tail (E := E) (pq := pq) hpq (Φ := Φ) (os := os) (dqf := dqf) (ss := ss) hcfg hrip h4 hal hsl hpm hpfr
      h0 hfs hR (hva _ ⟨hR, hRg X, fun h => absurd hal0 h⟩) hV hfa hfn0 hfn
    rw [h3] at T
    iapply T $$ Hc Ht HF HM HN HV HL Hs5 HR Hos HS Hbn Hd HB HSs HΦ
  · rw [if_neg (by revert hal0; bv_decide)] at hrip
    clear_stale
    ihave ⟨P0, Hx⟩ := (slots_split (a := sp - 136) (b := sp - 120) 2 14 (by bv_omega)).1 $$ Hx
    ihave ⟨%d0, %hd0, B0⟩ := xse_pair (sp - 136) $$ P0
    ihave ⟨P1, Hx⟩ := (slots_split (a := sp - 120) (b := sp - 104) 2 12 (by bv_omega)).1 $$ Hx
    ihave ⟨%d1, %hd1, B1⟩ := xse_pair (sp - 120) $$ P1
    ihave ⟨P2, Hx⟩ := (slots_split (a := sp - 104) (b := sp - 88) 2 10 (by bv_omega)).1 $$ Hx
    ihave ⟨%d2, %hd2, B2⟩ := xse_pair (sp - 104) $$ P2
    ihave ⟨P3, Hx⟩ := (slots_split (a := sp - 88) (b := sp - 72) 2 8 (by bv_omega)).1 $$ Hx
    ihave ⟨%d3, %hd3, B3⟩ := xse_pair (sp - 88) $$ P3
    ihave ⟨P4, Hx⟩ := (slots_split (a := sp - 72) (b := sp - 56) 2 6 (by bv_omega)).1 $$ Hx
    ihave ⟨%d4, %hd4, B4⟩ := xse_pair (sp - 72) $$ P4
    ihave ⟨P5, Hx⟩ := (slots_split (a := sp - 56) (b := sp - 40) 2 4 (by bv_omega)).1 $$ Hx
    ihave ⟨%d5, %hd5, B5⟩ := xse_pair (sp - 56) $$ P5
    ihave ⟨P6, Hx⟩ := (slots_split (a := sp - 40) (b := sp - 24) 2 2 (by bv_omega)).1 $$ Hx
    ihave ⟨%d6, %hd6, B6⟩ := xse_pair (sp - 40) $$ P6
    ihave ⟨%d7, %hd7, B7⟩ := xse_pair (sp - 24) $$ Hx
    iapply xse_mv0 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd0 $$ Hc B0
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B0
    iapply xse_mv1 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd1 $$ Hc B1
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B1
    iapply xse_mv2 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd2 $$ Hc B2
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B2
    iapply xse_mv3 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd3 $$ Hc B3
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B3
    iapply xse_mv4 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd4 $$ Hc B4
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B4
    iapply xse_mv5 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd5 $$ Hc B5
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B5
    iapply xse_mv6 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd6 $$ Hc B6
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B6
    iapply xse_mv7 (E := E) (Φ := Φ) hcfg hrip hgpr hzmm k4 hal hd7 $$ Hc B7
    iintro %f %⟨hcfg, hrip, hgpr, hzmm⟩ B7
    ihave B6 := xse_cons2 (a := sp - 40) (b := sp - 24) (by bv_omega) _ _ _ $$ [B6 B7]
    · iframe B6; iexact B7
    ihave B5 := xse_cons2 (a := sp - 56) (b := sp - 40) (by bv_omega) _ _ _ $$ [B5 B6]
    · iframe B5; iexact B6
    ihave B4 := xse_cons2 (a := sp - 72) (b := sp - 56) (by bv_omega) _ _ _ $$ [B4 B5]
    · iframe B4; iexact B5
    ihave B3 := xse_cons2 (a := sp - 88) (b := sp - 72) (by bv_omega) _ _ _ $$ [B3 B4]
    · iframe B3; iexact B4
    ihave B2 := xse_cons2 (a := sp - 104) (b := sp - 88) (by bv_omega) _ _ _ $$ [B2 B3]
    · iframe B2; iexact B3
    ihave B1 := xse_cons2 (a := sp - 120) (b := sp - 104) (by bv_omega) _ _ _ $$ [B1 B2]
    · iframe B1; iexact B2
    ihave B0 := xse_cons2 (a := sp - 136) (b := sp - 120) (by bv_omega) _ _ _ $$ [B0 B1]
    · iframe B0; iexact B1
    have h4 : (f .GPR)[4]! = sp - 216 := by rw [hgpr, k4]
    have h3 : (f .GPR)[3]! = Gr[7]! := by rw [hgpr, g3]
    ihave B0 := xse_toX _ _ $$ B0
    have hXl : (xseX Z).length = 16 := rfl
    have hR : (w0 :: s1 :: s2 :: s3 :: s4 :: s5 :: xseX Z).length = 22 := by simp [hXl]
    ihave HR := xse_rsa sp w0 s1 s2 s3 s4 s5 (xseX Z) $$ [H0 Hr1 Hr2 Hr3 Hr4 Hr5 B0]
    · iframe H0 Hr1 Hr2 Hr3 Hr4 Hr5 B0
    have hRx : ∀ j, j < 8 → (w0 :: s1 :: s2 :: s3 :: s4 :: s5 :: xseX Z).getD (6 + 2 * j) 0 =
        Z[j]!.extractLsb' 0 64 := by
      intro j hj
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
      all_goals exact xse_lo _
    have T := serr_tail (E := E) (pq := pq) hpq (Φ := Φ) (os := os) (dqf := dqf) (ss := ss) hcfg hrip h4 hal hsl hpm hpfr
      h0 hfs hR (hva _ ⟨hR, hRg (xseX Z), fun _ => hRx⟩) hV hfa hfn0 hfn
    rw [h3] at T
    iapply T $$ Hc Ht HF HM HN HV HL Hs5 HR Hos HS Hbn Hd HB HSs HΦ

spec_holds syntax_error_lit := by
  have hpm' := hs
  obtain ⟨_, hn, _⟩ := hpm'
  have hfs : s.length < 2 ^ 64 := by simp at hn; omega
  have hva : ∀ R, RsaOk f 1 R → VaF R [] s ⟨8, 48, 0⟩ [] := fun R _ => by
    simpa using xse_vaLits (R := R) (O := []) s h37 (VaF.nil ⟨8, 48, 0⟩ [])
  have hV : ∃ mr, FmtS s [] [] mr ∧ mr < 2 ^ 64 :=
    ⟨s.length, by simpa using xse_lits s h37 (FmtS.nil []), by omega⟩
  iintro #HC HV Hs HW HΦ
  ihave #HR := cCtx_rt $$ HC
  unfold rtCtx
  icases HR with ⟨%hpm, -, #HI, -⟩
  ihave HM := roImg_bytes (pm := pm) hs $$ HI
  iapply syntax_error_spec (dqf := .discard) (pf := pm) (fs := s) (ss := []) (args := []) hcfg hrip hal hsl
    hpm h0 hfs hva hV $$ HC HV Hs HW HM [] HΦ
  simp only [strsAt]; iempintro

end SafeJIT.X86.Sep
