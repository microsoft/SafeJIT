import SafeJIT.Holds
import SafeJIT.Jit.Intf.GuardBin

/-! The interface of `SafeJIT.Jit.GuardIntBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! The binary spec of `guard_int`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after a non-trivial `guardInt r k`. -/
def giRes (r k : Nat) (s : JS) : JS :=
  let s' := refineRes k AT_INT (deoptRes BNE T0 S4 s)
  { s' with buf := s'.buf ++ [encI 0 r 0 r 0x1b] }
theorem exec_guardInt_triv' (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 = AT_INT) :
    (exec (guardInt r k) i s).2 = { s with buf := s.buf ++ [encI 0 r 0 r 0x1b] } := by
  rw [guardInt_eq, if_pos (by simpa using h)]; simp [SEXT_W, ADDIW, exec_put]
theorem exec_guardInt' (r k : Nat) (i : JIn) (s : JS) (h : s.stype.getD k 0 ≠ AT_INT) :
    (exec (guardInt r k) i s).2 = giRes r k { s with buf := s.buf ++ [encI 48 r 5 T0 0x13] } := by
  rw [guardInt_eq, if_neg (by simpa using h)]
  simp only [gIntChk, exec_bind, SRLI, exec_put, exec_refine', exec_deoptIf', SEXT_W, ADDIW, giRes]
variable [G : EngineGS]

def GuardIntSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (r k : Nat), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true → (x 10).toNat % 8 = 0 →
  r < 32 → x 11 = BitVec.ofNat 64 r → x 12 = BitVec.ofNat 64 k → k < s.stype.length → s.buf.length + 3 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ slots (x 2 - BitVec.ofNat 64 (8 * 40)) 40 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    jK x f os 40 (guardInt r k) i s Φ -∗ WP (AExpr.run ⟨&guard_int#64, x, f⟩) {{ Φ }}
spec_theorem guard_int_bin : GuardIntSpec
