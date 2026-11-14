import SafeJIT.Holds
import SafeJIT.Jit.Intf.GuardBin
import SafeJIT.Jit.Intf.LoadStackBin

/-! The interface of `SafeJIT.Jit.LoadDblBin`: the specifications it proves, and the
definitions and lemmas other modules use (see `SafeJIT.Holds`). -/

/-! The binary spec of `load_double`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep SafeJIT.Image
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The state after `patchTo a t`. -/
def patchRes (a t : Nat) (s : JS) : JS :=
  { s with buf := s.buf.set a (patchW (s.buf.getD a 0) (poff a t)),
           failed := s.failed || !patchOk (s.buf.getD a 0) (poff a t) }
def wFCVT (fr : Nat) : W := encR 0x69 0 T1 0 fr 0x53
def wFMV (fr : Nat) : W := encR 0x79 0 T1 0 fr 0x53
/-- The generic (untyped) case of `ldRest`, before its final patch. -/
def ldG1 (fr : Nat) (s : JS) : JS :=
  let s1 := { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
    [wFCVT fr] ++ [encJ 0 ZERO] }
  let s3 := deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5) s1)
  { s3 with buf := s3.buf ++ [wFMV fr] }
def ldG (fr : Nat) (s : JS) : JS := patchRes (s.buf.length + 4) (ldG1 fr s).buf.length (ldG1 fr s)
theorem exec_deoptIf_full (f3 a b : Nat) (i : JIn) (s : JS) : exec (deoptIf f3 a b) i s = ((), deoptRes f3 a b s) := by
  rw [← exec_deoptIf']
theorem exec_ldRest_int (fr : Nat) (i : JIn) (s : JS) :
    (exec (ldRest fr AT_INT) i s).2 = { s with buf := s.buf ++ [encI 0 T1 0 T1 0x1b] ++ [wFCVT fr] } := by
  simp [ldRest, exec_bind, SEXT_W, ADDIW, FCVT_D_W, wFCVT]
theorem exec_ldRest_dbl (fr : Nat) (i : JIn) (s : JS) :
    (exec (ldRest fr AT_DOUBLE) i s).2 = { s with buf := s.buf ++ [wFMV fr] } := by
  simp [ldRest, exec_bind, FMV_D_X, wFMV, AT_INT, AT_DOUBLE]
theorem exec_ldRest_gen (fr t : Nat) (i : JIn) (s : JS) (h1 : t ≠ AT_INT) (h2 : t ≠ AT_DOUBLE) :
    (exec (ldRest fr t) i s).2 = ldG fr s := by
  simp only [ldRest, if_neg h1, if_neg h2, exec_bind, SRLI, exec_put, exec_branchFwd, SEXT_W, ADDIW, FCVT_D_W,
    exec_jumpFwd, exec_patchHere, exec_patchTo, exec_deoptIf_full, FMV_D_X, ldG, ldG1, patchRes, wFCVT, wFMV]
  simp [deoptRes]
theorem addiw_m1 {n : Nat} (h : n + 1 < 2 ^ 31) :
    BitVec.signExtend 64 (BitVec.extractLsb' 0 32 (BitVec.ofNat 64 (n + 1) + 18446744073709551615#64)) =
      BitVec.ofNat 64 n := by
  have e : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
    rw [show ∀ v : BitVec 64, v + 18446744073709551615#64 = v - 1#64 from fun v => by bv_decide,
      BitVec.ofNat_add, BitVec.add_sub_cancel]
  have e2 : BitVec.extractLsb' 0 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e, e2, sext_ofNat (by omega)]
theorem ldG_eq (fr : Nat) (s : JS) : ldG fr s =
    patchRes (s.buf.length + 4) ((deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
      { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
        [wFCVT fr] ++ [encJ 0 ZERO] })).buf.length + 1)
      { deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
          { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
            [wFCVT fr] ++ [encJ 0 ZERO] }) with
        buf := (deoptRes BGEU T0 S4 (patchRes (s.buf.length + 1) (s.buf.length + 5)
          { s with buf := s.buf ++ [encI 48 T1 5 T0 0x13] ++ [encB 0 S4 T0 BNE] ++ [encI 0 T1 0 T1 0x1b] ++
            [wFCVT fr] ++ [encJ 0 ZERO] })).buf ++ [wFMV fr] } := by
  unfold ldG ldG1; simp only [List.length_append, List.length_singleton]
variable [G : EngineGS]

/-- `load_double(j, fr, k)`: load operand-stack slot `k` and convert it to a double in `fr`. Its frame lies on
top of the 40 slots `load_stack` needs, so it uses 46 slots. -/
def LoadDoubleSpec : Prop := ∀ (x f : Nat → BitVec 64) (os : OS) (Φ : Byte → IP) (pm : Perm) (i : JIn) (s : JS)
  (fr k : Nat) (fp : Addr) (dq : DFrac), x 0 = 0 → x 3 = gpAddr → (x 2).toNat % 16 = 0 → pm.r = true →
  (x 10).toNat % 8 = 0 → fp.toNat % 8 = 0 → fr < 32 → x 11 = BitVec.ofNat 64 fr → x 12 = BitVec.ofNat 64 k →
  k < s.stype.length → i.fc.nlocals + k < 2 ^ 20 → s.buf.length + 16 < 2 ^ 28 →
  ⊢ textCode -∗ □ rtRo pm -∗ □ Φ 1 -∗ □ ptsN (fp + 20#64) .discard rwPerm 4 (BitVec.ofNat 32 i.fc.nlocals) -∗
    ptsN (x 10) dq rwPerm 8 fp -∗ slots (x 2 - BitVec.ofNat 64 (8 * 46)) 46 -∗ osIs os -∗
    stdStreams os -∗ errno -∗ allocInv -∗ jCore (x 10) s -∗
    (ptsN (x 10) dq rwPerm 8 fp -∗ jK x f os 46 (loadDouble fr (k : Int)) i s Φ) -∗
    WP (AExpr.run ⟨&load_double#64, x, f⟩) {{ Φ }}
spec_theorem load_double_bin : LoadDoubleSpec

end SafeJIT.Jit
