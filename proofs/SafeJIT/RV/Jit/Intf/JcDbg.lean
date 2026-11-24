import SafeJIT.Holds
import SafeJIT.RV.Sep.Intf.Disasm
import SafeJIT.RV.Sep.Intf.StrtodTail
import SafeJIT.RV.Jit.Intf.StrategyBin
import SafeJIT.RV.Jit.Intf.Put

/-! The interface of `SafeJIT.Jit.JcDbg`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! `jit_compile`'s debugging output: `opt.trace_jit` and `opt.dump_jit` (`src/jit.c`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The registers `compile_pass`'s debugging output keeps: all but the caller-saved ones, `ra`,
`s0`, `s1`, `s2`, `s3` and `s6`. -/
def JdK (y y' : Nat → BitVec 64) : Prop := ∀ r, r ∉ callerSaved → r ∉ [1, 8, 9, 18, 19, 22] → y' r = y r

section
variable [G : EngineGS]

/-- The words `C` of the mapped code at `mem`, readable. -/
def codeRd (mem : Addr) (C : List W) : IP :=
  iprop(□ ∀ k, ⌜k < C.length⌝ → ptsN (mem + BitVec.ofNat 64 (4 * k)) .discard (Perm.ofProt 5#64) 4 (C.getD k 0))
instance {mem C} : Persistent (codeRd (G := G) mem C) := by unfold codeRd; infer_instance

/-- What the debugging output needs of `install_code`'s result `r`: `NULL`, or a `JitCode` whose
`mem` holds the code `C`. -/
def jcRes (r : Addr) (C : List W) : IP :=
  iprop(⌜r = 0⌝ ∨ ∃ mem : Addr, ⌜r.toNat % 8 = 0 ∧ mem.toNat % 4 = 0⌝ ∗ ptsN r .discard rwPerm 8 mem ∗ codeRd mem C)
instance {r C} : Persistent (jcRes (G := G) r C) := by unfold jcRes; infer_instance

end

section
variable [G : EngineGS] [HG : HeapGS]

/-- `+0x170` to `+0x3f4`: after `install_code` returned `r` (in `a0`), the compiled
function's `opt.trace_jit` line (or the failure line if `r` is `NULL`) and `opt.dump_jit` listing,
on the native stack `slots (S - 8 K) K` below the frame; `s6 = r`. -/
spec_theorem jc_dbg {y f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo}
    {S fp r pmA : Addr} {C : List W} {P : List Int} {nj K : Nat} {b12 b13 : BitVec 8} {g : BitVec 32}
    (y0 : y 0 = 0) (y2 : y 2 = S) (y3 : y 3 = gpAddr) (y8 : y 8 = &opt#64) (y9 : y 9 = fp) (y10 : y 10 = r)
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hKd : diW nj ≤ K) (hpr : pr.r = true)
    (hC : C.length < 2 ^ 28) (hpm : pmA.toNat % 4 = 0) (hP : P.length = fi.fc.len)
    (hPv : ∀ (t : Nat) (v : Int), P[t]? = some v → 0 ≤ v → v ≤ C.length ∧ 0 ≤ fi.fc.depthAt t)
    (hP1 : ∀ v ∈ P, -2 ^ 31 ≤ v ∧ v < 2 ^ 28) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ Φ 1 -∗ □ objAt fp (.fn fi) -∗
      □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗ □ ((&opt#64 + 13#64) ↦ₘ{.discard} ⟨rwPerm, b13⟩) -∗
      jcRes r C -∗ slots S 4 -∗ ptsN (S + 32#64) (.own 1) rwPerm 8 fp -∗
      ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
      bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 348#64) (.own 1) rwPerm 4 g -∗
      slots (S + 512#64) 6 -∗ slots (S + 568#64) 2 -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
      (∀ y' f', ⌜JdK y y' ∧ y' 22 = r ∧ FAgS f f'⌝ -∗
        slots S 4 -∗ ptsN (S + 32#64) (.own 1) rwPerm 8 fp -∗
        ptsN (S + 48#64) (.own 1) rwPerm 4 (BitVec.ofNat 32 C.length) -∗ ptsN (S + 56#64) (.own 1) rwPerm 8 pmA -∗
        bytesAt pmA rwPerm (codeBytes (P.map (BitVec.ofInt 32))) -∗ ptsN (S + 348#64) (.own 1) rwPerm 4 g -∗
        slots (S + 512#64) 6 -∗ slots (S + 568#64) 2 -∗
        slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗ globalsInv -∗ joinSt nj -∗
        WP (AExpr.run ⟨&compile_pass+0x3f4#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x170#64, y, f⟩) {{ Φ }}

/-- `+0x468` to `+0x3f4`: a failed compilation's `opt.trace_jit` line; `s6 = NULL`. -/
spec_theorem jc_fail {y f : Nat → BitVec 64} {Φ : Byte → IP} {pr : Perm} {fi : FnInfo} {S fp : Addr}
    {K : Nat} {b12 : BitVec 8} (y0 : y 0 = 0) (y2 : y 2 = S) (y3 : y 3 = gpAddr) (y9 : y 9 = fp)
    (hS : S.toNat % 16 = 0) (hK : 8 * K ≤ S.toNat) (hK1 : 166 ≤ K) (hpr : pr.r = true) :
    ⊢ textCode -∗ □ rtCtx pr -∗ □ objAt fp (.fn fi) -∗ □ ((&opt#64 + 12#64) ↦ₘ{.discard} ⟨rwPerm, b12⟩) -∗
      slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
      (∀ y' f', ⌜JdK y y' ∧ y' 22 = 0 ∧ FAgS f f'⌝ -∗ slots (S - BitVec.ofNat 64 (8 * K)) K -∗ rtWorld -∗
        WP (AExpr.run ⟨&compile_pass+0x3f4#64, y', f'⟩) {{ Φ }}) -∗
      WP (AExpr.run ⟨&compile_pass+0x468#64, y, f⟩) {{ Φ }}

end

end SafeJIT.Jit
