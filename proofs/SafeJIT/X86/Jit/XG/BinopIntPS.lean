import SafeJIT.X86.Jit.XG.BinopIntH

/-! `gen_binop_int`: the setup of the three patch loops (`patch_here(j, nz)` with `nz` in `ebp`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

theorem xbi_open_buf {j : Addr} {bs : List Byte} :
    xjBuf j bs ⊢ ∃ (b : Addr) (cap : Nat), ⌜cap ≤ max 4096 (2 * bs.length) ∧ bs.length < 2 ^ 29⌝ ∗
      ptsN (j + 8#64) (.own 1) rwPerm 8 b ∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) ∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) ∗ gbuf b cap bs := by
  unfold xjBuf; exact .rfl

theorem xbi_close_buf {j b : Addr} {bs : List Byte} {cap : Nat}
    (h1 : cap ≤ max 4096 (2 * bs.length)) (h2 : bs.length < 2 ^ 29) :
    ⊢ ptsN (j + 8#64) (.own 1) rwPerm 8 b -∗ ptsN (j + 16#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 bs.length) -∗
      ptsN (j + 20#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 cap) -∗ gbuf b cap bs -∗ xjBuf j bs := by
  iintro Hpb Hlen Hcap Bc
  unfold xjBuf
  iexists b, cap
  isplitr
  · ipureintro; exact ⟨h1, h2⟩
  iframe Hpb Hlen Hcap Bc

theorem xbi_ps1 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

theorem xbi_ps5 (nz : Nat) : BitVec.setWidth 32 (BitVec.ofNat 64 nz) = BitVec.ofNat 32 nz := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega

theorem xbi_ps0 (nz : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 nz + 4#64))) =
      BitVec.ofNat 32 (nz + 4) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem xbi_ps2 (L nz : Nat) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 L - BitVec.ofNat 32 (nz + 4))) =
      Jit.relTo nz L := by
  unfold Jit.relTo
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

theorem xbi_ps3 (nz : Nat) (h : nz < 2 ^ 29) :
    BitVec.signExtend 64 (BitVec.ofNat 32 nz) = BitVec.ofNat 64 (nz + 0) := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false (by simp [BitVec.msb_eq_decide]; omega)]
  apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxHeartbeats 32000000 in
/-- `MUL` from `0x410bf4`: the setup of the patch loop at `0x410c04` and the loop. -/
theorem xbi_psM {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {nz : Nat} {v0 v1 : BitVec 64}
    (hN : 2 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410bf4#64) (h4 : (f .GPR)[4]! = c - 16)
    (hc16 : 16 ≤ c.toNat) (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 nz)
    (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ xgW e (N - 2) (c - 16) s -∗
      ptsN (c - 16) (.own 1) rwPerm 8 v0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 v1 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410c1c#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e N c (Jit.jexec (Jit.patchHere nz) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Q0 Q1 K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xbi_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 8 (c - 16) v0,
    show c - 8 = c - 16 + 8#64 by bv_omega, ptsN_eq_bytes 8 (c - 16 + 8#64) v1]
  -- mov 0x10(%rbx),%edi
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- lea 4(%rbp),%eax; xor %ecx,%ecx; sub %eax,%edi; movslq %ebp,%rax
  xstep Hc
  xstep Hc
  have e7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; xreg; exact xbi_ps1 _
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (nz + 4) := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps0 _
  xstep Hc
  rw [e7, e0] at hgpr
  have e5 : gpr32 f 5 = BitVec.ofNat 32 nz := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps5 _
  xstep Hc
  rw [e5] at hgpr
  -- pop %rbp; pop %r12
  xstep Hc with Q0 (v := v0)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc with Q1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  clear hzf hsf hpf hcf hof
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave HB := xbi_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %s.buf %(Nat.le_refl _) Hs Hos HB
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s) hN hc16 $$ HW Q0 [Q1]
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (nz + 0) := by xreg; exact xbi_ps3 _ (by omega)
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by xreg
  have r7 : gpr32 f 7 = Jit.relTo nz s.buf.length := by simp only [gpr32]; xreg; exact xbi_ps2 _ _
  have q1 : (0x410c04#64 : Addr) ∈ xbiPH := by simp [xbiPH]
  have q2 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have q3 : XbiR e d (f .GPR) := by
    exact ⟨by xreg; exact g3, by xreg; exact g13⟩
  iapply (xbi_patch (E := E) (Φ := Φ) q1 hcfg (by rw [hrip]) q2 q3 r1 r0 r7 hnz) $$ Hc HW
  iintro %f' %⟨hc', hr', h4', hR'⟩ HW
  iapply K $$ %f' %⟨hc', by rw [hr']; decide, h4', hR'⟩ HW

set_option maxHeartbeats 32000000 in
/-- `DIV` from `0x410cdd`: the setup of the patch loop at `0x410cee` and the loop. -/
theorem xbi_psD {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {nz : Nat} {v0 v1 : BitVec 64}
    (hN : 2 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410cdd#64) (h4 : (f .GPR)[4]! = c - 16)
    (hc16 : 16 ≤ c.toNat) (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 nz)
    (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ xgW e (N - 2) (c - 16) s -∗
      ptsN (c - 16) (.own 1) rwPerm 8 v0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 v1 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410d06#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e N c (Jit.jexec (Jit.patchHere nz) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Q0 Q1 K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xbi_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 8 (c - 16) v0,
    show c - 8 = c - 16 + 8#64 by bv_omega, ptsN_eq_bytes 8 (c - 16 + 8#64) v1]
  -- mov 0x10(%rbx),%edi
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- lea 4(%rbp),%eax; pop %r8; xor %ecx,%ecx; pop %r9; sub %eax,%edi; movslq %ebp,%rax
  xstep Hc
  xstep Hc with Q0 (v := v0)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc with Q1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  have e7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; xreg; exact xbi_ps1 _
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (nz + 4) := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps0 _
  xstep Hc
  rw [e7, e0] at hgpr
  have e5 : gpr32 f 5 = BitVec.ofNat 32 nz := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps5 _
  xstep Hc
  rw [e5] at hgpr
  clear hzf hsf hpf hcf hof
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave HB := xbi_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %s.buf %(Nat.le_refl _) Hs Hos HB
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s) hN hc16 $$ HW Q0 [Q1]
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (nz + 0) := by xreg; exact xbi_ps3 _ (by omega)
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by xreg
  have r7 : gpr32 f 7 = Jit.relTo nz s.buf.length := by simp only [gpr32]; xreg; exact xbi_ps2 _ _
  have q1 : (0x410cee#64 : Addr) ∈ xbiPH := by simp [xbiPH]
  have q2 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have q3 : XbiR e d (f .GPR) := by
    exact ⟨by xreg; exact g3, by xreg; exact g13⟩
  iapply (xbi_patch (E := E) (Φ := Φ) q1 hcfg (by rw [hrip]) q2 q3 r1 r0 r7 hnz) $$ Hc HW
  iintro %f' %⟨hc', hr', h4', hR'⟩ HW
  iapply K $$ %f' %⟨hc', by rw [hr']; decide, h4', hR'⟩ HW

set_option maxHeartbeats 32000000 in
/-- `MOD` from `0x410ef1`: the setup of the patch loop at `0x410f00` and the loop. -/
theorem xbi_psR {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {N : Nat} {f : Regs} {s : Jit.JS}
    {c : Addr} {d : Int} {nz : Nat} {v0 v1 : BitVec 64}
    (hN : 2 ≤ N) (hcfg : Cfg f) (hrip : f .RIP = 0x410ef1#64) (h4 : (f .GPR)[4]! = c - 16)
    (hc16 : 16 ≤ c.toNat) (hR : XbiR e d (f .GPR)) (h5 : (f .GPR)[5]! = BitVec.ofNat 64 nz)
    (hnz : nz + 4 ≤ s.buf.length) :
    ⊢ codeAt 0x410900#64 xbinCode -∗ xgW e (N - 2) (c - 16) s -∗
      ptsN (c - 16) (.own 1) rwPerm 8 v0 -∗ ptsN (c - 8) (.own 1) rwPerm 8 v1 -∗
      (∀ f', ⌜Cfg f' ∧ f' .RIP = 0x410f18#64 ∧ (f' .GPR)[4]! = c ∧ XbiR e d (f' .GPR)⌝ -∗
        xgW e N c (Jit.jexec (Jit.patchHere nz) e.i s).2 -∗ WP (AExpr.run f') @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc HW Q0 Q1 K
  have g3 := hR.r3
  have g13 := hR.r13
  generalize hG : f .GPR = G0 at *
  ihave ⟨Hs, Hos, HB, Cl⟩ := xgW_buf0 $$ HW
  ihave ⟨%b, %cap, %⟨hc1, hc2⟩, Hpb, Hlen, Hcap, Bc⟩ := xbi_open_buf $$ HB
  rw [ptsN_eq_bytes 4 (e.j + 16#64) (BitVec.ofNat 32 s.buf.length), ptsN_eq_bytes 8 (c - 16) v0,
    show c - 8 = c - 16 + 8#64 by bv_omega, ptsN_eq_bytes 8 (c - 16 + 8#64) v1]
  -- mov 0x10(%rbx),%edi
  xstep Hc with Hlen (v := BitVec.ofNat 32 s.buf.length)
  all_goals try (first | rw [g3] | (xreg; rw [g3]))
  all_goals try pside
  -- lea 4(%rbp),%eax; pop %rcx; xor %ecx,%ecx; pop %rsi; sub %eax,%edi; movslq %ebp,%rax
  xstep Hc
  xstep Hc with Q0 (v := v0)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  xstep Hc
  xstep Hc with Q1 (v := v1)
  all_goals try (first | rw [h4] | (xreg; rw [h4]))
  all_goals try mside
  have e7 : gpr32 f 7 = BitVec.ofNat 32 s.buf.length := by
    simp only [gpr32]; xreg; exact xbi_ps1 _
  have e0 : gpr32 f 0 = BitVec.ofNat 32 (nz + 4) := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps0 _
  xstep Hc
  rw [e7, e0] at hgpr
  have e5 : gpr32 f 5 = BitVec.ofNat 32 nz := by
    simp only [gpr32]; xreg; rw [h5]; exact xbi_ps5 _
  xstep Hc
  rw [e5] at hgpr
  clear hzf hsf hpf hcf hof
  ihave Hlen := ptsN_of_bytes $$ Hlen
  ihave Q0 := ptsN_of_bytes $$ Q0
  ihave Q1 := ptsN_of_bytes $$ Q1
  ihave HB := xbi_close_buf hc1 hc2 $$ Hpb Hlen Hcap Bc
  ihave HW := Cl $$ %s.buf %(Nat.le_refl _) Hs Hos HB
  ihave HW := xbi_cl2 (e := e) (N := N) (c := c) (s := s) hN hc16 $$ HW Q0 [Q1]
  · rw [show c - 8 = c - 16 + 8#64 by bv_omega]; iexact Q1
  have r0 : (f .GPR)[0]! = BitVec.ofNat 64 (nz + 0) := by xreg; exact xbi_ps3 _ (by omega)
  have r1 : (f .GPR)[1]! = BitVec.ofNat 64 (8 * 0) := by xreg
  have r7 : gpr32 f 7 = Jit.relTo nz s.buf.length := by simp only [gpr32]; xreg; exact xbi_ps2 _ _
  have q1 : (0x410f00#64 : Addr) ∈ xbiPH := by simp [xbiPH]
  have q2 : (f .GPR)[4]! = c := by xreg; rw [h4]; bv_omega
  have q3 : XbiR e d (f .GPR) := by
    exact ⟨by xreg; exact g3, by xreg; exact g13⟩
  iapply (xbi_patch (E := E) (Φ := Φ) q1 hcfg (by rw [hrip]) q2 q3 r1 r0 r7 hnz) $$ Hc HW
  iintro %f' %⟨hc', hr', h4', hR'⟩ HW
  iapply K $$ %f' %⟨hc', by rw [hr']; decide, h4', hR'⟩ HW

end SafeJIT.X86.Sep
