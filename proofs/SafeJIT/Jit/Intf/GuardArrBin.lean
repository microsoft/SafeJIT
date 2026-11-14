import SafeJIT.Holds
import SafeJIT.Jit.Intf.GuardBin

/-! The interface of `SafeJIT.Jit.GuardArrBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! The binary spec of `guard_array` (specialised by GCC to `r = A0`). -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- `SLLI A0 A0 16; SRLI A0 A0 16`. -/
def gaM (s : JS) : JS := { s with buf := s.buf ++ [encI 16 A0 1 A0 0x13] ++ [encI 16 A0 5 A0 0x13] }
/-- `LWU T0 A0 AR_TYPE; ADDI T1 ZERO OBJ_ARRAY; deoptIf BNE T0 T1; refine k AT_ARRAY`. -/
def gaT (k : Nat) (s : JS) : JS :=
  refineRes k AT_ARRAY (deoptRes BNE T0 T1
    { s with buf := s.buf ++ [encI AR_TYPE A0 6 T0 3] ++ [encI OBJ_ARRAY ZERO 0 T1 0x13] })
/-- `SRLI T0 A0 48; ADDI T1 S4 (TAG_OBJ - TAG_INT); deoptIf BNE T0 T1`. -/
def gaTagS (s : JS) : JS :=
  deoptRes BNE T0 T1 { s with buf := s.buf ++ [encI 48 A0 5 T0 0x13] ++ [encI (TAG_OBJ - TAG_INT) S4 0 T1 0x13] }
/-- The mask and the (conditional) type check. -/
def gaFin (k : Nat) (s : JS) : JS := if s.stype.getD k 0 = AT_ARRAY then gaM s else gaT k (gaM s)
theorem gaTagS_stype (s : JS) : (gaTagS s).stype = s.stype := by
  unfold gaTagS deoptRes; split <;> rfl
theorem exec_guardArray' (k : Nat) (i : JIn) (s : JS) :
    (exec (guardArray A0 k) i s).2 = if s.stype.getD k 0 = AT_ARRAY then gaM s else gaFin k (gaTagS s) := by
  rw [guardArray_eq]
  by_cases h : s.stype.getD k 0 = AT_ARRAY
  · rw [if_pos (by simpa using h), if_pos h]; simp [gaMask, gaM, exec_bind, SLLI, SRLI, exec_put]
  · rw [if_neg (by simpa using h), if_neg h, gaFin, gaTagS_stype, if_neg h]
    simp [gaTag, gaMask, gaTy, gaM, gaT, gaTagS, exec_bind, SLLI, SRLI, ADDI, LWU, exec_put, exec_deoptIf',
      exec_refine']
variable [G : EngineGS]

def GuardArraySpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (k : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  x 11 = BitVec.ofNat 64 k → k < s.stype.length → s.buf.length + 8 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    jK x f os 40 (guardArray A0 k) i s Φ -∗ WP (AExpr.run ⟨&guard_array#64, x, f⟩) {{ Φ }}
spec_theorem guard_array_bin : GuardArraySpec

end SafeJIT.Jit
