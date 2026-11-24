import SafeJIT.X86.Jit.Intf.Inv

/-! The interface of the code of the remaining non-arithmetic instructions in x86 JIT code
(`SafeJIT.X86.Jit.XOp*`): conditional jumps, `CALL`, arrays and elements, objects and
properties (with the inline-cache fast paths). Each statement has the shape of the per-opcode
obligation documented in `SafeJIT.X86.Jit.Intf.Inv`.

As on RV64 (`SafeJIT.Jit.Intf.{Cond,Call,NewArr,ArrElem,ArrSet,ArrOps,ObjRt,PropRt}`), except:
instructions that may deoptimize take `q < 2 ^ 31` (the stub's offset fits a `rel32`), and
conditional jumps take `hlab` (the target's code offset fits a `rel32`); and the element
instructions have one rule for both strategies (with the virtual stack only for `S_ARRAY`).

Virtual stack: the instructions that `virtKeep` compiles with all slots flushed take
`s.virt = false` and the plain resources; the conditional jumps may take their condition pending,
the element instructions (with the `S_ARRAY` strategy) all their operands. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- `JMP_IF_FALSE t`/`JMP_IF_TRUE t` (with feedback). -/
spec_theorem xwp_CJ {op : Nat} {v : BitVec 64} (hop : op = Sep.Op.JMP_IF_FALSE ∨ op = Sep.Op.JMP_IF_TRUE)
    (hfb : fbAt ε.i pc ≠ 0) (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hms : st.length < ε.i.fc.maxStack) (hlab : xjLab ε.i (ε.i.fc.u16 (pc + 1)) < 2 ^ 31)
    (hq : q < 2 ^ 31) (hs : XStW s) (hpb : st.length ≤ s.pb) (hvf : s.virt = false → st.length + 1 ≤ s.pb)
    (hvs : s.virt = true → strategy ε.i pc = S_BOOL ∨ strategy ε.i pc = S_INT ∨
      s.stype.getD st.length 0 = AT_BOOL) (hpk : ε.i.fc.maxStack ≤ s.pkind.length)
    (hpa : ε.i.fc.maxStack ≤ s.parg.length)
    (hc : XCF ε.i q s (jexec (genInsn pc op ((st ++ [v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKDP ε Φ q (jexec (genInsn pc op ((st ++ [v]).length : Int)) ε.i s).2 s ls (st ++ [v]) -∗
      xjKF ε Φ (jexec (genInsn pc op ((st ++ [v]).length : Int)) ε.i s).2 st.length -∗
      ▷ xjKJ ε Φ (ε.i.fc.u16 (pc + 1)) s.head -∗ xtyOk s ls (st ++ [v]) -∗
      xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [v]) -∗
      ▷ VC (G := G) (J := x86Jit) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `CALL argc` on the stack `st ++ c :: args` with `args.length = argc` (calling back into the
VM, so the continuation holds in any later heap epoch). -/
spec_theorem xwp_CALL {c : BitVec 64} {args : List (BitVec 64)} (hb : ε.i.fc.byte (pc + 1) = args.length)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 + args.length ≤ ε.i.fc.maxStack) (hs : XStW s) (hvf : s.virt = false)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.CALL ((st ++ c :: args).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ (∀ HG1 : HeapGS, xjCtx (HG := HG1) ε Φ -∗
        xjKF (HG := HG1) ε Φ (jexec (genInsn pc Sep.Op.CALL ((st ++ c :: args).length : Int)) ε.i s).2
          (st.length + 1)) -∗
      xtyOk s ls (st ++ c :: args) -∗ xjRes ε Φ ls (st ++ c :: args) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `NEW_ARRAY n` on the stack `st ++ es` with `es.length = n`. -/
spec_theorem xwp_NEW_ARRAY {es : List (BitVec 64)} (hu : ε.i.fc.u16 (pc + 1) = es.length)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + es.length ≤ ε.i.fc.maxStack) (hms1 : st.length + 1 ≤ ε.i.fc.maxStack) (hs : XStW s) (hvf : s.virt = false)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.NEW_ARRAY ((st ++ es).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genInsn pc Sep.Op.NEW_ARRAY ((st ++ es).length : Int)) ε.i s).2
        (st.length + 1) -∗
      xtyOk s ls (st ++ es) -∗ xjRes ε Φ ls (st ++ es) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `GET_ELEM` (with feedback). -/
spec_theorem xwp_GET_ELEM {a b : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31) (hs : XStW s)
    (hV : XVOk ε.i s (st.length + 2)) (hvs : s.virt = true → strategy ε.i pc = S_ARRAY)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 s ls (st ++ [a, b]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_ELEM ((st ++ [a, b]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a, b]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `SET_ELEM` (with feedback). -/
spec_theorem xwp_SET_ELEM {a b v : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 3 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31) (hs : XStW s)
    (hV : XVOk ε.i s (st.length + 3)) (hvs : s.virt = true → strategy ε.i pc = S_ARRAY)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 s ls
        (st ++ [a, b, v]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.SET_ELEM ((st ++ [a, b, v]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a, b, v]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a, b, v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `GET_LENGTH` (with feedback). -/
spec_theorem xwp_GET_LENGTH {a : BitVec 64} (hfb : fbAt ε.i pc ≠ 0)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hq : q < 2 ^ 31) (hs : XStW s)
    (hV : XVOk ε.i s (st.length + 1)) (hvs : s.virt = true → strategy ε.i pc = S_ARRAY)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKDP ε Φ q (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 s ls (st ++ [a]) -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_LENGTH ((st ++ [a]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [a]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [a]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `NEW_OBJECT`. -/
spec_theorem xwp_NEW_OBJECT (hop : ε.i.fc.byte pc = Sep.Op.NEW_OBJECT)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms1 : st.length + 1 ≤ ε.i.fc.maxStack) (hs : XStW s) (hvf : s.virt = false)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.NEW_OBJECT (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKF ε Φ (jexec (genInsn pc Sep.Op.NEW_OBJECT (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjRes ε Φ ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `GET_PROP n` (through its inline cache). -/
spec_theorem xwp_GET_PROP {v : BitVec 64} (hop : ε.i.fc.byte pc = Sep.Op.GET_PROP)
    (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 1 ≤ ε.i.fc.maxStack) (hs : XStW s) (hvf : s.virt = false)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_PROP ((st ++ [v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.GET_PROP ((st ++ [v]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [v]) -∗ xjRes ε Φ ls (st ++ [v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `SET_PROP n` (through its inline cache). -/
spec_theorem xwp_SET_PROP {o w : BitVec 64} (hop : ε.i.fc.byte pc = Sep.Op.SET_PROP)
    (hd : 0 ≤ ε.i.fc.depthAt pc)
    (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length) (hls : ls.length = ε.i.fc.nlocals)
    (hms : st.length + 2 ≤ ε.i.fc.maxStack) (hs : XStW s) (hvf : s.virt = false)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_PROP ((st ++ [o, w]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKF ε Φ (jexec (genInsn pc Sep.Op.SET_PROP ((st ++ [o, w]).length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls (st ++ [o, w]) -∗ xjRes ε Φ ls (st ++ [o, w]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

end

end SafeJIT.X86.Jit
