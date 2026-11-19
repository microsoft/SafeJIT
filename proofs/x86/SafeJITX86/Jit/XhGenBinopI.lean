/-
`gen_binop`, integer path (`0x40a610`): the split after the two `guard_int` calls (`0x40a68c`)
into the compare ops (`xgbi_cmp_spec`) and the arithmetic ops (`xgbi_ar_spec`).
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopN

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The guarded operand loads. -/
def xgbiLd (d : Int) : Jit.JM Unit := do
  Jit.loadStack Jit.RAX (d - 2)
  Jit.loadStack Jit.RCX (d - 1)
  Jit.guardInt Jit.RAX (d - 2)
  Jit.guardInt Jit.RCX (d - 1)

/-- The compare ops after the guarded loads: `cmp rax, rcx` and a set-bool store or a fused branch. -/
def xgbiCmpP (op : Nat) (d : Int) (br : Option (Nat × Nat)) : Jit.JM Unit := do
  let cc := Jit.compareCc op
  Jit.ALU Jit.ALU_CMP 1 Jit.RAX Jit.RCX
  match br with
  | some (_, target) =>
    Jit.jumpToPcIf (some (if br.map (·.1) = some Sep.Op.JMP_IF_TRUE then cc else cc ^^^ 1)) target
  | none =>
    Jit.setBool cc
    Jit.storeStack Jit.RAX (d - 2) Jit.AT_BOOL

/-- The arithmetic ops after the guarded loads. -/
def xgbiArP (op : Nat) (d : Int) : Jit.JM Unit := do
  Jit.genIntArith op
  Jit.boxInt Jit.RAX
  Jit.storeStack Jit.RAX (d - 2) Jit.AT_INT

theorem xgbi_jexec {pc op : Nat} {d : Int} {br : Option (Nat × Nat)} {i : Jit.JIn} {s : Jit.JS}
    (hst : Jit.strategy i pc = Jit.S_INT) :
    (Jit.jexec (Jit.genBinop pc op d br) i s).2 =
      (Jit.jexec (if Jit.isCompare op then xgbiCmpP op d br else xgbiArP op d) i
        (Jit.jexec (xgbiLd d) i s).2).2 := by
  simp only [Jit.genBinop, Jit.jexec_bind, Jit.jexec_read, hst, if_true, xgbiLd]
  by_cases h : Jit.isCompare op = true
  · simp only [h, if_true, xgbiCmpP, Jit.jexec_bind]
    rcases br with _ | ⟨b, t⟩ <;> simp [Jit.jexec_bind]
  · simp only [h, if_false, Bool.false_eq_true, xgbiArP, Jit.jexec_bind]

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- (a) The compare ops of the integer path, from `0x40a68c` (after the second `guard_int`);
`s` is the state after the guarded loads. -/
spec_theorem xgbi_cmp_spec {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a68c#64)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (h13 : match br with
      | none => (f .GPR)[13]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o ∧
          (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hcmp : Jit.isCompare op = true)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → (o = 34 ∨ o = 35) ∧ t < s.pcMap.length ∧ t < 2 ^ 31)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hF : s.fix.length + 1 < 2 ^ 27) (hl : s.buf.length + 1536 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (xgbiCmpP op (d : Int) br) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

/-- (b) The arithmetic ops of the integer path, from `0x40a68c` (after the second `guard_int`);
`s` is the state after the guarded loads. -/
spec_theorem xgbi_ar_spec {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s : Jit.JS} {op d : Nat}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a68c#64)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (hop : Jit.isBinop op = true) (hcmp : Jit.isCompare op = false)
    (hd : 2 ≤ d) (hds : d ≤ s.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hl : s.buf.length + 1536 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (Jit.jexec (xgbiArP op (d : Int)) i s).2 -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end main

end SafeJIT.X86.Sep
