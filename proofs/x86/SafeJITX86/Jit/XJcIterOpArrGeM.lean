import SafeJITX86.SpecParam
import SafeJITX86.Jit.XJcIterOpArr

/-! # `xji_case` for `GET_ELEM`: the model's two paths -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SafeJIT.X86.Jit
open SafeJIT.Sep

/-- The two `LOAD`s of the array and the index. -/
def xjo12GeS1 (i : JIn) (d : Nat) (s : JS) : JS :=
  (jexec (emit 0 1 0x8b 6 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int)) i
    (jexec (emit 0 1 0x8b 7 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) i s).2).2

/-- The array path (`strategy = S_ARRAY`). -/
def xjo12GeA (i : JIn) (d : Nat) (s : JS) : JS :=
  xjo12Sst (jexec (emit 0 1 0x89 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) i
    (jexec (emit 0 1 0x8b 0 true 11 0) i (jexec elemAddr i (jexec (guardInt 6 ((d - 1 : Nat) : Int)) i
      (jexec (guardArray RDI ((d - 2 : Nat) : Int)) i s).2).2).2).2).2 (d - 2) 0

/-- The generic path (`CALL_M(j, H_GET_ELEM)`). -/
def xjo12GeG (i : JIn) (d : Nat) (s : JS) : JS :=
  xjo12Sst (jexec (emit 0 1 0x89 0 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) i
    (jexec (CALL_M 13 24) i s).2).2 (d - 2) 0

theorem xjo12_genInsn_39' (pc d : Nat) (i : JIn) (s : JS) (hfk : ¬ fbAt i pc = 0) (hd : 2 ≤ d) :
    jexec (genInsn pc 39 d) i s = (0, if strategy i pc = 4 then xjo12GeA i d (xjo12GeS1 i d s)
      else xjo12GeG i d (xjo12GeS1 i d s)) := by
  rw [xjo12_genInsn_39 pc d i s hfk]
  simp only [xjo12GeA, xjo12GeG, xjo12GeS1]
  rw [show ((i.fc.nlocals : Int) + ((d : Int) - 2)) * 8 = (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int) by omega,
    show ((i.fc.nlocals : Int) + ((d : Int) - 1)) * 8 = (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int) by omega,
    show (d : Int) - 2 = ((d - 2 : Nat) : Int) by omega, show (d : Int) - 1 = ((d - 1 : Nat) : Int) by omega,
    Int.toNat_natCast]
  rfl

theorem xjo12_S1_buf (i : JIn) (d : Nat) (s : JS) : (xjo12GeS1 i d s).buf.length ≤ s.buf.length + 24 := by
  have h1 := (xg_emit 0 1 0x8b 7 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)).le i s
  have h2 := (xg_emit 0 1 0x8b 6 true 3 (((i.fc.nlocals + (d - 1)) * 8 : Nat) : Int)).le i
    (jexec (emit 0 1 0x8b 7 true 3 (((i.fc.nlocals + (d - 2)) * 8 : Nat) : Int)) i s).2
  unfold xjo12GeS1; omega

theorem xjo12_S1_TL (i : JIn) (d : Nat) (s : JS) (h : XJiTL i s) : XJiTL i (xjo12GeS1 i d s) := by
  unfold xjo12GeS1
  exact xji_TL_jexec (XJiTL.emit_spec _ _ _ _ _ _ _) i _ (xji_TL_jexec (XJiTL.emit_spec _ _ _ _ _ _ _) i _ h)

end SafeJIT.X86.Jit
