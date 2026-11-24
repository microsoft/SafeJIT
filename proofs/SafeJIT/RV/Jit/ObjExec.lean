import SafeJIT.RV.Jit.Em

set_option linter.unusedSectionVars false

/-! The code `genObjOp` emits for `NEW_OBJECT`, `GET_PROP` and `SET_PROP`. -/

namespace SafeJIT.Jit
open SafeJIT.Proc SafeJIT.Sep

/-- The words `genIcCheck A0 A1` emits. -/
def icW : List W := [0x3055293#32, 0x3a0313#32, 0x629063#32, 0x1051293#32, 0x102d293#32, 0x2e303#32,
  0x400693#32, 0xd31063#32, 0x82b303#32, 0x5b683#32, 0xd31063#32]

theorem exec_genIcCheck (i : JIn) (s : JS) :
    exec (genIcCheck A0 A1) i s = ([s.buf.length + 2, s.buf.length + 7, s.buf.length + 10],
      { s with buf := s.buf ++ icW }) := by
  simp only [genIcCheck, exec_bind, exec_branchFwd, exec_put, SRLI, ADDI, SLLI, LWU, LD, exec_pure]
  simp
  rfl

theorem exec_genGetProp (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genGetProp pc d) i s).2 =
      let s2 := (exec (LI A1 (icAddr i pc)) i (exec (loadStack A0 (d - 1)) i s).2).2
      let L := s2.buf.length
      let s4 := (exec (put 0x69063#32) i (exec (put 0x85b683#32) i { s2 with buf := s2.buf ++ icW }).2).2
      let s5 := (exec (put 111#32) i (exec (put 0x2b503#32) i (exec (put 0xd282b3#32) i (exec (put 0x369693#32) i
        (exec (put 0x102b283#32) i (exec (put 0x145e683#32) i s4).2).2).2).2).2).2
      let s6 := (exec (patchTo (L + 12) (L + 19)) i (exec (patchTo (L + 10) (L + 19)) i
        (exec (patchTo (L + 7) (L + 19)) i (exec (patchTo (L + 2) (L + 19)) i s5).2).2).2).2
      let s7 := (exec (put 0x280e7#32) i (exec (put 0x48b3283#32) i { s6 with buf := s6.buf ++ spillCode 0 (nlr i) }).2).2
      (exec (storeStack A0 (d - 1) AT_UNKNOWN) i (exec (patchTo (L + 18) (L + 19 + (nlr i + 2))) i s7).2).2 := by
  simp only [genGetProp, exec_bind, exec_read, exec_genIcCheck, exec_branchFwd, exec_jumpFwd, patchAll,
    exec_patchHere, exec_pure, callHelper, exec_spillLocals, spillCode_length, LD, LWU, SLLI, ADD, JALR, exec_put, patchTo_len, List.length_append,
    List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_nil, icW]
  rfl

theorem exec_genSetProp (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genSetProp pc d) i s).2 =
      let s2 := (exec (loadStack A2 (d - 1)) i (exec (LI A1 (icAddr i pc)) i (exec (loadStack A0 (d - 2)) i s).2).2).2
      let L := s2.buf.length
      let s4 := (exec (put 0x68063#32) i (exec (put 0x85b683#32) i (exec (put 0xc33023#32) i
        (exec (put 0xd30333#32) i (exec (put 0x369693#32) i (exec (put 0x102b303#32) i
        (exec (put 0x145e683#32) i { s2 with buf := s2.buf ++ icW }).2).2).2).2).2).2).2
      let s5 := (exec (put 111#32) i (exec (put 0x60513#32) i
        (exec (patchTo (L + 17) (L + 19)) i (exec (put 0xd2b423#32) i s4).2).2).2).2
      let s6 := (exec (patchTo (L + 10) (L + 21)) i
        (exec (patchTo (L + 7) (L + 21)) i (exec (patchTo (L + 2) (L + 21)) i s5).2).2).2
      let s7 := (exec (put 0x280e7#32) i (exec (put 0x50b3283#32) i { s6 with buf := s6.buf ++ spillCode 0 (nlr i) }).2).2
      (exec (storeStack A0 (d - 2) (s.stype.getD (d - 1).toNat 0)) i (exec (patchTo (L + 20) (L + 21 + (nlr i + 2))) i s7).2).2 := by
  simp only [genSetProp, setPropHead, setPropTail, setPropHit, stypeAt, exec_bind, exec_read, exec_get,
    exec_genIcCheck, exec_branchFwd, exec_jumpFwd, patchAll,
    exec_patchHere, exec_pure, callHelper, exec_spillLocals, spillCode_length, LD, LWU, SLLI, ADD, SD, ADDI, JALR, exec_put, patchTo_len, List.length_append,
    List.cons_append, List.nil_append, List.append_assoc, List.length_cons, List.length_nil, icW]
  rfl

theorem exec_OBJ {pc op : Nat} {d : Int} {i : JIn} {s : JS} (h42 : 42 ≤ op) (h44 : op ≤ 44) :
    exec (genInsn pc op d) i s = (0, (exec (genObjOp pc d) i s).2) := by
  obtain rfl | rfl | rfl : op = 42 ∨ op = 43 ∨ op = 44 := by omega
  all_goals simp +decide [genInsn, exec_bind, exec_read, exec_map, -exec_put]

theorem exec_genObjOp (pc : Nat) (d : Int) (i : JIn) (s : JS) :
    (exec (genObjOp pc d) i s).2 =
      if i.fc.byte pc = 42 then (exec (callHelper H_NEW_OBJECT >>= fun _ => storeStack A0 d AT_UNKNOWN) i s).2
      else if i.fc.byte pc = 43 then (exec (genGetProp pc d) i s).2
      else (exec (genSetProp pc d) i s).2 := by
  simp only [genObjOp, exec_bind, exec_read, Sep.Op.NEW_OBJECT, Sep.Op.GET_PROP]
  by_cases h42 : i.fc.byte pc = 42
  · simp [h42, exec_bind]
  · by_cases h43 : i.fc.byte pc = 43
    · simp [h43]
    · simp [h42, h43]

end SafeJIT.Jit
