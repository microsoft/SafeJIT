/-
`gen_binop`, `S_DOUBLE` path: the compare branch (from the arithmetic/compare dispatch at
`0x40a53d`, after both `load_double` calls) as a branch specification `xgbd_cmp_spec`.
-/
import SafeJITX86.SpecParam
import SafeJITX86.Jit.XhGenBinopN
import SafeJITX86.Jit.XhGenBinopDM

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The final state of the compare branch from the state `s2` after both loads
(`xgbd_jexec_un`, `xgbd_jexec_fu`). -/
def xgbdCmpPost (i : Jit.JIn) (op d : Nat) (br : Option (Nat × Nat)) (s2 : Jit.JS) : Jit.JS :=
  match br with
  | none =>
    { s2 with buf := s2.buf ++ xgbdCmpB op ++ xgbdUnB op i.fc.nlocals (d - 2),
              stype := s2.stype.set (d - 2) 3, ssrc := s2.ssrc.set (d - 2) (-1) }
  | some (o, t) =>
    (Jit.jexec (Jit.jumpToPcIf (some (if (o = 35) ≠ xgbdNeg op then 5 else 4)) t) i
      { s2 with buf := s2.buf ++ xgbdCmpB op ++ xgbdTestB }).2

section main
variable [G : EngineGS] [J : SafeJIT.Sep.JitModel] [HG : HeapGS]

/-- The compare branch of the double path of `gen_binop`: from `0x40a53d` (`xmm0`/`xmm1`
loaded, state `s2`, empty pool) with a non-arithmetic `op`, to the epilogue or the tail call
of `jump_to_pc_if`. -/
spec_theorem xgbd_cmp_spec {E : CoPset} {Φ : Byte → IP} {Gr : Vector (BitVec 64) 16} {f : Regs} {pm : Perm}
    {sp ra j p pmp : Addr} {dq dq' : DFrac} {pm' : Perm} {os : OS} {i : Jit.JIn} {s2 : Jit.JS} {op d : Nat}
    {br : Option (Nat × Nat)}
    (hR : xgboR sp j 0 f) (hrip : f .RIP = 0x40a53d#64) (h8 : (f .GPR)[8]! = p)
    (h5 : (f .GPR)[5]!.setWidth 32 = BitVec.ofNat 32 op)
    (h12 : (f .GPR)[12]!.setWidth 32 = BitVec.ofNat 32 (d - 2))
    (h15 : (f .GPR)[15]!.setWidth 32 = BitVec.ofNat 32 (d - 1))
    (h13 : match br with
      | none => (f .GPR)[13]!.setWidth 32 = 0xffffffff#32
      | some (o, t) => (f .GPR)[13]!.setWidth 32 = BitVec.ofNat 32 o ∧
          (f .GPR)[14]!.setWidth 32 = BitVec.ofNat 32 t)
    (hop : Jit.isBinop op = true) (hna : ¬ (op = 8 ∨ op = 9 ∨ op = 10 ∨ op = 11))
    (hd : 2 ≤ d) (hds : d ≤ s2.stype.length) (hnl : i.fc.nlocals + d < 2 ^ 20)
    (hbr : ∀ o t, br = some (o, t) → Jit.isCompare op = true ∧ (o = 34 ∨ o = 35) ∧ t < s2.pcMap.length ∧ t < 2 ^ 31)
    (hal : sp.toNat % 16 = 8) (hsl : 440 ≤ sp.toNat) (hpr' : pm'.r = true)
    (hF : s2.fix.length + 1 < 2 ^ 27) (hl : s2.buf.length + 1024 < 2 ^ 29) :
    ⊢ codeAt 0x40a3d0#64 xgboCode -∗ □ rtCtx pm -∗ □ Φ 1 -∗
      □ ptsN (p + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗ xgboF sp j p pmp dq os [] s2 -∗
      xgboFr sp Gr ra dq' pm' -∗
      xgboK E Φ sp ra dq' pm' Gr j p dq os pmp (xgbdCmpPost i op d br s2) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; E {{ Φ }}

end main

end SafeJIT.X86.Sep
