import SafeJIT.X86.Jit.XG.CompilePassF
import SafeJIT.X86.Sep.CompProgA

/-! # `compile_pass`: the entry (`0x411660` → `0x4117a0`)

The prologue (pushes, frame, `rep stosq` zeroing the `struct J` at `rsp + 0x30`), the stores of
the arguments and the `xmalloc`s of `pc_map`, `head` (filled with `0xff`), `stype`, `ssrc` and
`ltype`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep.XCp
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

variable [G : EngineGS]

set_option hygiene false in
macro "xms" : tactic => `(tactic| all_goals try (first
  | (show Mem.readable _ _ _; simpa using hdat.readable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | (show Mem.writable _ _ _; simpa using hdat.writable hfit rfl (n := 1) (off := 0) (by simp [bytesOf]))
  | (show Holds _ _ _ _; exact hdat.store (n := 1) (by simp [bytesOf]) (by decide) _)
  | (show Canonical _; simpa using (huser 0 (by simp [bytesOf])).canonical)
  | (show Mem.readable _ _ _; mside) | (show Mem.writable _ _ _; mside)
  | (show Writes _ _ _ _; mside) | (show Holds _ _ _ _; mside) | (show Canonical _; mside)))


set_option maxHeartbeats 8000000 in
/-- The prologue, `0x411660` → `0x411694`. -/
theorem xcp_a0 {E : CoPset} {Φ : Byte → IP} {f : Regs} {S0 : Addr}
    (hcfg : Cfg f) (hrip : f .RIP = 0x411660#64) (h4 : (f .GPR)[4]! = S0) (hS : 552 ≤ S0.toNat) :
    ⊢ codeAt 0x411660#64 xcpCode -∗ slots (S0 - 48) 6 -∗ slots (S0 - 552 + 0x30#64) 55 -∗
      (∀ g, ⌜Cfg g ∧ g .RIP = 0x411694#64 ∧ (g .GPR)[4]! = S0 - 552 ∧ (g .GPR)[5]! = (f .GPR)[7]! ∧
          (g .GPR)[12]! = S0 - 552 + 0x30#64 ∧ (g .GPR)[13]!.setWidth 8 = (f .GPR)[1]!.setWidth 8 ∧
          (g .GPR)[6]! = (f .GPR)[6]! ∧ (g .GPR)[2]! = (f .GPR)[2]! ∧ (g .GPR)[14]! = 8#64 ∧
          (g .GPR)[3]! = 1#64⌝ -∗
        ptsN (S0 - 48) (.own 1) rwPerm 8 (f .GPR)[3]! -∗ ptsN (S0 - 40) (.own 1) rwPerm 8 (f .GPR)[5]! -∗
        ptsN (S0 - 32) (.own 1) rwPerm 8 (f .GPR)[12]! -∗ ptsN (S0 - 24) (.own 1) rwPerm 8 (f .GPR)[13]! -∗
        ptsN (S0 - 16) (.own 1) rwPerm 8 (f .GPR)[14]! -∗ ptsN (S0 - 8) (.own 1) rwPerm 8 (f .GPR)[15]! -∗
        bytesAt (S0 - 552 + 0x30#64) rwPerm (List.replicate 440 0) -∗
        WP (AExpr.run g) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro #Hc Hf Hz K
  generalize hG : f .GPR = Gr0 at *
  ihave ⟨⟨%w1, P3⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w2, P5⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w3, P12⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w4, P13⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w5, P14⟩, Hf⟩ := slots_succ.1 $$ Hf
  ihave ⟨⟨%w6, P15⟩, -⟩ := slots_succ.1 $$ Hf
  rw [show S0 - 48 + 8 = S0 - 40 by bv_omega, show S0 - 40 + 8 = S0 - 32 by bv_omega,
    show S0 - 32 + 8 = S0 - 24 by bv_omega, show S0 - 24 + 8 = S0 - 16 by bv_omega,
    show S0 - 16 + 8 = S0 - 8 by bv_omega]
  -- push %r15; xor %eax,%eax; push %r14; mov $8,%r14d; push %r13; mov %ecx,%r13d; mov $0x37,%ecx
  rw [ptsN_eq_bytes 8 (S0 - 8) w6]
  xstep Hc with P15 writes (bytesOf 8 Gr0[15]!)
  all_goals try (rw [h4])
  xms
  rw [h4] at hgpr
  xstep Hc
  rw [ptsN_eq_bytes 8 (S0 - 16) w5, show S0 - 16 = S0 - 8 - 8 by bv_omega]
  xstep Hc with P14 writes (bytesOf 8 Gr0[14]!)
  all_goals try (xreg; done)
  xms
  xstep Hc
  rw [ptsN_eq_bytes 8 (S0 - 24) w4, show S0 - 24 = S0 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P13 writes (bytesOf 8 Gr0[13]!)
  all_goals try (xreg; done)
  xms
  have h1 : (f .GPR)[1]! = Gr0[1]! := by xreg
  xstep Hc
  xstep Hc
  -- push %r12; push %rbp; mov %rdi,%rbp; push %rbx; mov $1,%ebx
  rw [ptsN_eq_bytes 8 (S0 - 32) w3, show S0 - 32 = S0 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P12 writes (bytesOf 8 Gr0[12]!)
  all_goals try (xreg; done)
  xms
  rw [ptsN_eq_bytes 8 (S0 - 40) w2, show S0 - 40 = S0 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P5 writes (bytesOf 8 Gr0[5]!)
  all_goals try (xreg; done)
  xms
  xstep Hc
  rw [ptsN_eq_bytes 8 (S0 - 48) w1, show S0 - 48 = S0 - 8 - 8 - 8 - 8 - 8 - 8 by bv_omega]
  xstep Hc with P3 writes (bytesOf 8 Gr0[3]!)
  all_goals try (xreg; done)
  xms
  xstep Hc
  -- sub $0x1f8,%rsp; lea 0x30(%rsp),%r12; mov %r12,%rdi
  xstep Hc
  xstep Hc
  xstep Hc
  rw [show S0 - 8 - 8 = S0 - 16 by bv_omega, show S0 - 16 - 8 = S0 - 24 by bv_omega,
    show S0 - 24 - 8 = S0 - 32 by bv_omega, show S0 - 32 - 8 = S0 - 40 by bv_omega,
    show S0 - 40 - 8 = S0 - 48 by bv_omega] at *
  ihave P3 := ptsN_of_bytes $$ P3
  ihave P5 := ptsN_of_bytes $$ P5
  ihave P12 := ptsN_of_bytes $$ P12
  ihave P13 := ptsN_of_bytes $$ P13
  ihave P14 := ptsN_of_bytes $$ P14
  ihave P15 := ptsN_of_bytes $$ P15
  have e1 := hgpr
  generalize hG1 : f .GPR = G1 at *
  have c4 : G1[4]! = S0 - 552 := by rw [e1]; xcps; bv_omega
  have c5 : G1[5]! = Gr0[7]! := by rw [e1]; xcps
  have c12 : G1[12]! = S0 - 552 + 0x30#64 := by rw [e1]; xcps; bv_omega
  have c7 : G1[7]! = S0 - 552 + 0x30#64 := by rw [e1]; xcps; bv_omega
  have c0 : G1[0]! = 0#64 := by rw [e1]; xcps
  have c1 : G1[1]! = 0x37#64 := by rw [e1]; xcps
  have c14 : G1[14]! = 8#64 := by rw [e1]; xcps; try rfl
  have c3 : G1[3]! = 1#64 := by rw [e1]; xcps; try rfl
  have c13 : G1[13]!.setWidth 8 = Gr0[1]!.setWidth 8 := by rw [e1]; xcps; simp only [gpr32, h1]; bv_decide
  have c6 : G1[6]! = Gr0[6]! := by rw [e1]; xcps
  have c2 : G1[2]! = Gr0[2]! := by rw [e1]; xcps
  clear e1 hgpr
  -- rep stos %rax,%es:(%rdi)
  ihave B := slots_any 55 _ $$ Hz
  unfold anyBytes
  ihave ⟨%dst, %hdl, B⟩ := B
  iapply (wp_stosq_any (a := 0x411660#64) (bs := xcpCode) (d := S0 - 552 + 0x30#64) (N := 55)
    (pd := rwPerm) (by simp [hdl]) hcfg hrip (by decide +kernel) (by rw [hG1]; exact c7) (by rw [hG1]; exact c0)
    (by rw [hG1]; exact (congrArg BitVec.toNat c1).trans rfl) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl rfl) $$ Hc B
  inext
  iintro B %f3 %hm3
  obtain ⟨hcfg3, hrip3, hg3, -, -, -, -, -, -⟩ := hm3
  simp only [vectorUpdate, Functions.RDI, Functions.RCX, hG1] at hg3
  iapply K $$ %f3 %⟨hcfg3, by rw [hrip3]; rfl, by rw [hg3]; xcps; exact c4, by rw [hg3]; xcps; exact c5,
    by rw [hg3]; xcps; exact c12, by rw [hg3]; xcps; exact c13, by rw [hg3]; xcps; exact c6,
    by rw [hg3]; xcps; exact c2, by rw [hg3]; xcps; exact c14, by rw [hg3]; xcps; exact c3⟩ P3 P5 P12 P13 P14 P15 B

theorem xcp_sh4 (N : Nat) (hN : N ≤ 65535) :
    BitVec.signExtend 64 (BitVec.ofNat 32 N) <<< (2#8 &&& 63#8) = BitVec.ofNat 64 (4 * N) := by
  have h0 : ∀ b : BitVec 32, b < 65536#32 →
      BitVec.signExtend 64 b <<< (2#8 &&& 63#8) = BitVec.setWidth 64 b * 4#64 := by
    intro b hb; bv_decide
  rw [h0 _ (by rw [BitVec.lt_def]; simp; omega)]
  apply BitVec.eq_of_toNat_eq
  simp
  omega

theorem xcp_fnms {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 24#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.maxStack) := by
  unfold fnRo; iintro ⟨-, -, -, H, -⟩; iexact H

theorem xcp_fnnl {p : Addr} {fi : FnInfo} :
    fnRo p fi ⊢ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 fi.fc.nlocals) := by
  unfold fnRo; iintro ⟨-, -, H, -⟩; iexact H

set_option hygiene false in
macro "xmsr" : tactic => `(tactic| all_goals try (first
  | (show Mem.readable _ _ _; subst hra; mside) | (show Mem.writable _ _ _; subst hra; mside)
  | (show Writes _ _ _ _; subst hra; mside) | (show Holds _ _ _ _; subst hra; mside)
  | (show Canonical _; subst hra; mside)))

macro "xjns" : tactic => `(tactic| (simp (disch := decide) only [vector_set!_getElem!_ne, vector_set!_getElem!_self]))

macro "xside " t:tactic : tactic =>
  `(tactic| all_goals try ((fail_if_success (show Iris.ProofMode.Entails' _ _)); $t))

set_option hygiene false in
macro "xk " t:term : tactic => `(tactic| first | (xreg; exact $t) | (xreg; done) | (rw [hgpr]; exact $t) | (rw [hgpr]; done))

end SafeJIT.X86.Sep.XCp
