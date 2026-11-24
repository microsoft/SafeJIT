import SafeJIT.X86.Jit.XGenBuf
import SafeJIT.X86.Jit.XG.Arr

/-! Small lemmas shared by the arithmetic generator proofs (group VSARITH), previously taken from
the `gen_const`, `elem_addr` and `canon_nan` proofs. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

theorem vsarith_jexec_modify (g : Jit.JS → Jit.JS) (i : Jit.JIn) (s : Jit.JS) :
    Jit.jexec (modify g : Jit.JM Unit) i s = ((), g s) := rfl

theorem vsarith_deopt_len (c : Nat) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.deoptIf (some c)) i s).2.buf.length ≤ s.buf.length + 6 := by
  by_cases h : s.guards.length = 64
  · simp [Jit.deoptIf, Jit.jexec_bind, h, Jit.fail, vsarith_jexec_modify]
  · simp [Jit.deoptIf, Jit.jexec_bind, h, vsarith_jexec_modify, Jit.branchFwd, Jit.put8, Jit.len,
      Jit.le32]

theorem vsarith_li_len (d : Nat) (v : Int) (i : Jit.JIn) (s : Jit.JS) :
    (Jit.jexec (Jit.LI d v) i s).2.buf.length ≤ s.buf.length + 14 := by
  rw [Jit.jexec_LI]
  have := xg_emitB_len 0 1 0xc7 0 false d 0
  simp only [Jit.liB, List.length_append]
  repeat' split
  all_goals simp_all [Jit.le32]
  all_goals omega

/-- The buffer after the first `i` bytes of the patch. -/
def vsarithPB (bs : List Byte) (a : Nat) (v : BitVec 32) : Nat → List Byte
  | 0 => bs
  | i + 1 => (vsarithPB bs a v i).set (a + i) (v.extractLsb' (8 * i) 8)

theorem vsarithPB_length (bs : List Byte) (a : Nat) (v : BitVec 32) (i : Nat) :
    (vsarithPB bs a v i).length = bs.length := by
  induction i with
  | zero => rfl
  | succ i ih => simp [vsarithPB, ih]

theorem vsarith_n8 (i : Nat) (hi : i < 4) :
    (BitVec.ofNat 64 (8 * i)).setWidth 8 &&& 31#8 = BitVec.ofNat 8 (8 * i) := by
  obtain _ | _ | _ | _ | i := i <;> first | decide | omega

theorem vsarith_byte (v : BitVec 32) (i : Nat) (hi : i < 4) :
    ((v >>> BitVec.ofNat 8 (8 * i)).setWidth 64).setWidth 8 = v.extractLsb' (8 * i) 8 := by
  obtain _ | _ | _ | _ | i := i
  all_goals first | omega | (apply BitVec.eq_of_getElem_eq; intro k hk; simp <;> omega)

end SafeJIT.X86.Sep
