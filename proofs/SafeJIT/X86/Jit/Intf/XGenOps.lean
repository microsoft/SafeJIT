import SafeJIT.X86.Jit.Intf.XGenW

/-! # The generators of the x86 JIT: the instructions (interfaces)

The specifications of the per-instruction generators of `src/x86_64/jit.c` in the calling
convention `XGSpec` (`Intf/XGenW`; see `Intf/XGenLeaf` for the conventions of the hypotheses).

The binary operations take the conditional jump fused into a comparison, if any, as
`branch : Option (Nat × Nat)` (`(branch_op, branch_target)`; `branch_op = -1` without one),
see `XBr` and `XBrOk`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

/-- The arguments `branch_op` (register `r1`) and `branch_target` (`r2`) for `br`. -/
def XBr (f : Regs) (r1 r2 : Nat) (br : Option (Nat × Nat)) : Prop :=
  (f .GPR)[r1]!.setWidth 32 = (match br with | none => 0xffffffff#32 | some b => BitVec.ofNat 32 b.1) ∧
    ∀ b, br = some b → (f .GPR)[r2]!.setWidth 32 = BitVec.ofNat 32 b.2

/-- A fused branch is a `JMP_IF_FALSE`/`JMP_IF_TRUE` into the function. -/
def XBrOk (len : Nat) (br : Option (Nat × Nat)) : Prop :=
  ∀ b, br = some b → (b.1 = Op.JMP_IF_FALSE ∨ b.1 = Op.JMP_IF_TRUE) ∧ b.2 < len

variable [G : EngineGS]

/-! ## Binary and unary operations -/

/-- **`gen_binop_int(j, op, d, branch_op, branch_target)`**: `Jit.genBinopInt`. -/
spec_theorem gen_binop_int_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int} {br : Option (Nat × Nat)}
    (hc : XGC e f &gen_binop_int#64) (hn : 54 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hbr : XBr f 1 8 br) (hop : op < 256) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hbr' : XBrOk e.fi.fc.len br)
    (hl : s.buf.length + 4096 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genBinopInt op d br) noRes

/-- **`gen_binop_double(j, op, d, branch_op, branch_target)`**: `Jit.genBinopDouble`. -/
spec_theorem gen_binop_double_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int} {br : Option (Nat × Nat)}
    (hc : XGC e f &gen_binop_double#64) (hn : 56 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hbr : XBr f 1 8 br) (hop : op < 256) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hbr' : XBrOk e.fi.fc.len br)
    (hl : s.buf.length + 4096 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genBinopDouble op d br) noRes

/-- **`gen_binop_generic(j, op, d, branch_op, branch_target)`**: `Jit.genBinopGeneric`. -/
spec_theorem gen_binop_generic_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int} {br : Option (Nat × Nat)}
    (hc : XGC e f &gen_binop_generic#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hbr : XBr f 1 8 br) (hop : op < 256) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hbr' : XBrOk e.fi.fc.len br)
    (hl : s.buf.length + 4096 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genBinopGeneric op d br) noRes

/-- **`gen_binop(j, pc, op, d, branch_op, branch_target)`**: `Jit.genBinop`. -/
spec_theorem gen_binop_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc op : Nat} {d : Int} {br : Option (Nat × Nat)}
    (hc : XGC e f &gen_binop#64) (hn : 56 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d)
    (hbr : XBr f 8 9 br) (hpc : pc < e.fi.fc.len) (hop : op < 256) (hd0 : 2 ≤ d)
    (hd : d ≤ e.fi.fc.maxStack) (hbr' : XBrOk e.fi.fc.len br)
    (hl : s.buf.length + 4096 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genBinop pc op d br) noRes

/-- **`gen_unop_int(j, op, d)`**: `Jit.genUnopInt`. -/
spec_theorem gen_unop_int_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int}
    (hc : XGC e f &gen_unop_int#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hop : op < 256) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 4096 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genUnopInt op d) noRes

/-- **`gen_unop_bool(j, d)`**: `Jit.genUnopBool`. -/
spec_theorem gen_unop_bool_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Int}
    (hc : XGC e f &gen_unop_bool#64) (hn : 48 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 4096 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genUnopBool d) noRes

/-- **`gen_unop_double(j, op, d)`**: `Jit.genUnopDouble`. -/
spec_theorem gen_unop_double_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int}
    (hc : XGC e f &gen_unop_double#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hop : op < 256) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 4096 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genUnopDouble op d) noRes

/-- **`gen_unop_generic(j, op, d)`**: `Jit.genUnopGeneric`. -/
spec_theorem gen_unop_generic_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {op : Nat} {d : Int}
    (hc : XGC e f &gen_unop_generic#64) (hn : 48 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 op) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hop : op < 256) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 4096 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genUnopGeneric op d) noRes

/-- **`gen_unop(j, pc, op, d)`**: `Jit.genUnop`. -/
spec_theorem gen_unop_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc op : Nat} {d : Int}
    (hc : XGC e f &gen_unop#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hop : op < 256) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 4096 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genUnop pc op d) noRes

/-! ## Jumps -/

/-- **`gen_cond_jump(j, pc, op, d, target)`**: `Jit.genCondJump`. -/
spec_theorem gen_cond_jump_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc op : Nat} {d : Int} {t : Nat}
    (hc : XGC e f &gen_cond_jump#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 op)
    (h1 : (f .GPR)[1]!.setWidth 32 = BitVec.ofInt 32 d) (h8 : (f .GPR)[8]!.setWidth 32 = BitVec.ofNat 32 t)
    (hpc : pc < e.fi.fc.len) (hop : op < 256) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (ht : t < e.fi.fc.len)
    (hl : s.buf.length + 1024 < 2 ^ 29) (hF : s.fix.length < 2 ^ 26) :
    ⊢ XGSpec e Φ E n f s (Jit.genCondJump pc op d t) noRes

/-- **`gen_return(j, d)`**: `Jit.genReturn`. -/
spec_theorem gen_return_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Int}
    (hc : XGC e f &gen_return#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genReturn d) noRes

/-! ## Arrays and objects -/

/-- **`gen_get_elem(j, pc, d)`**: `Jit.genGetElem`. -/
spec_theorem gen_get_elem_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_get_elem#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genGetElem pc d) noRes

/-- **`gen_set_elem(j, pc, d)`**: `Jit.genSetElem`. -/
spec_theorem gen_set_elem_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_set_elem#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hd0 : 3 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genSetElem pc d) noRes

/-- **`gen_get_length(j, pc, d)`**: `Jit.genGetLength`. -/
spec_theorem gen_get_length_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_get_length#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc < e.fi.fc.len) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genGetLength pc d) noRes

/-- **`gen_ic_check(j, obj, ic, miss)`**: `Jit.genIcCheck`, writing the three miss branches to
`miss[0..2]` (in the caller's frame, the extra resource) and returning their number `3`. -/
spec_theorem gen_ic_check_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {obj ic : Nat} {miss : Addr}
    (hc : XGC e f &gen_ic_check#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 obj) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofNat 32 ic)
    (h1 : (f .GPR)[1]! = miss) (hobj : obj < 16) (hic : ic < 16)
    (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ XGSpecR e Φ E n f s (Jit.genIcCheck obj ic) (anyBytes miss 12)
      (fun ms f' => iprop(⌜eaxRes 3 f' ∧ ms.length = 3⌝ ∗
        bytesAt miss rwPerm (xjI32 (ms.map (BitVec.ofNat 32)))))

/-- **`gen_get_prop(j, pc, d)`**: `Jit.genGetProp` (`GET_PROP`, with its `u16` operand). -/
spec_theorem gen_get_prop_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_get_prop#64) (hn : 54 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc + 3 ≤ e.fi.fc.len) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genGetProp pc d) noRes

/-- **`gen_set_prop(j, pc, d)`**: `Jit.genSetProp` (`SET_PROP`, with its `u16` operand). -/
spec_theorem gen_set_prop_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_set_prop#64) (hn : 54 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc + 3 ≤ e.fi.fc.len) (hd0 : 2 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genSetProp pc d) noRes

/-- **`gen_obj_op(j, pc, d)`**: `Jit.genObjOp` (`NEW_OBJECT` pushes, `GET_PROP` pops one,
`SET_PROP` two). -/
spec_theorem gen_obj_op_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {pc : Nat} {d : Int}
    (hc : XGC e f &gen_obj_op#64) (hn : 54 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 pc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hpc : pc + Sep.opSize (e.fi.fc.byte pc) ≤ e.fi.fc.len)
    (hop : Op.NEW_OBJECT ≤ e.fi.fc.byte pc ∧ e.fi.fc.byte pc ≤ Op.SET_PROP)
    (hd : if e.fi.fc.byte pc = Op.NEW_OBJECT then 0 ≤ d ∧ d < e.fi.fc.maxStack
      else if e.fi.fc.byte pc = Op.GET_PROP then 1 ≤ d ∧ d ≤ e.fi.fc.maxStack
      else 2 ≤ d ∧ d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 2048 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genObjOp pc d) noRes

/-- **`gen_new_array(j, n, d)`**: `Jit.genNewArray` (the `na` elements are popped). -/
spec_theorem gen_new_array_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {na : Nat} {d : Int}
    (hc : XGC e f &gen_new_array#64) (hn : 52 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 na) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hna : na < 2 ^ 16) (hd0 : (na : Int) ≤ d) (hd : d - na < e.fi.fc.maxStack) (hd' : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genNewArray na d) noRes

/-- **`gen_call(j, argc, d)`**: `Jit.genCall`. -/
spec_theorem gen_call_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {argc : Nat} {d : Int}
    (hc : XGC e f &gen_call#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 argc) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hargc : argc < 256) (hd0 : argc + 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genCall argc d) noRes

/-! ## Constants, locals, globals, stack -/

/-- **`gen_const(j, v, d)`**: `Jit.genConst` (the value `v` in `rsi`; no code: slot `d` becomes
pending `P_CONST`). -/
spec_theorem gen_const_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {v : BitVec 64} {d : Int}
    (hc : XGC e f &gen_const#64) (hn : 4 ≤ n)
    (h6 : (f .GPR)[6]! = v) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hd0 : 0 ≤ d) (hd : d < e.fi.fc.maxStack) :
    ⊢ XGSpec e Φ E n f s (Jit.genConst v d) noRes

/-- **`gen_dup(j, d)`**: `Jit.genDup`. -/
spec_theorem gen_dup_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Int}
    (hc : XGC e f &gen_dup#64) (hn : 44 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (hd0 : 1 ≤ d) (hd : d < e.fi.fc.maxStack)
    (hl : s.buf.length + 128 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genDup d) noRes

/-- **`gen_dup2(j, d)`**: `Jit.genDup2`. -/
spec_theorem gen_dup2_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {d : Int}
    (hc : XGC e f &gen_dup2#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofInt 32 d) (hd0 : 2 ≤ d) (hd : d + 1 < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genDup2 d) noRes

/-- **`gen_get_local(j, l, d)`**: `Jit.genGetLocal` (no code: slot `d` becomes pending `P_LOCAL`). -/
spec_theorem gen_get_local_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {l : Nat} {d : Int}
    (hc : XGC e f &gen_get_local#64) (hn : 4 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 l) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hlo : l < e.fi.fc.nlocals) (hd0 : 0 ≤ d) (hd : d < e.fi.fc.maxStack) :
    ⊢ XGSpec e Φ E n f s (Jit.genGetLocal l d) noRes

/-- **`gen_set_local(j, l, d)`**: `Jit.genSetLocal`. -/
spec_theorem gen_set_local_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {l : Nat} {d : Int}
    (hc : XGC e f &gen_set_local#64) (hn : 50 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 l) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hlo : l < e.fi.fc.nlocals) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genSetLocal l d) noRes

/-- **`gen_get_global(j, g, d)`**: `Jit.genGetGlobal`. -/
spec_theorem gen_get_global_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {g : Nat} {d : Int}
    (hc : XGC e f &gen_get_global#64) (hn : 40 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 g) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hg : g < 2 ^ 16) (hd0 : 0 ≤ d) (hd : d < e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genGetGlobal g d) noRes

/-- **`gen_set_global(j, g, d)`**: `Jit.genSetGlobal`. -/
spec_theorem gen_set_global_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    {g : Nat} {d : Int}
    (hc : XGC e f &gen_set_global#64) (hn : 46 ≤ n)
    (h6 : (f .GPR)[6]!.setWidth 32 = BitVec.ofNat 32 g) (h2 : (f .GPR)[2]!.setWidth 32 = BitVec.ofInt 32 d)
    (hg : g < 2 ^ 16) (hd0 : 1 ≤ d) (hd : d ≤ e.fi.fc.maxStack)
    (hl : s.buf.length + 256 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s (Jit.genSetGlobal g d) noRes

/-- **`gen_prologue(j)`**: `Jit.genPrologue` (entry, deopt exit, epilogue). -/
spec_theorem gen_prologue_spec {e : XGEnv} {Φ : Byte → IP} {E : CoPset} {n : Nat} {f : Regs} {s : Jit.JS}
    (hc : XGC e f &gen_prologue#64) (hn : 48 ≤ n)
    (hl : s.buf.length + 1024 < 2 ^ 29) :
    ⊢ XGSpec e Φ E n f s Jit.genPrologue noRes

end SafeJIT.X86.Sep
