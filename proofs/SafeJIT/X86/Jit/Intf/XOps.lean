import SafeJIT.X86.Jit.Intf.Inv

/-! The interface of the code of the non-arithmetic instructions in x86 JIT code
(`SafeJIT.X86.Jit.XOp*`): constants, stack shuffles, locals, globals, jumps, `RETURN` and the
deoptimization of instructions without feedback. Each statement has the shape of the per-opcode
obligation documented in `SafeJIT.X86.Jit.Intf.Inv`.

The virtual instructions (`POP` … `SET_GLOBAL`) run with `s.virt = true` and take and leave the
stack slots from the pending base on pending (`xjResP`/`xjKFP`), as on RV64; `JMP` and `RETURN`
run with nothing pending (`xjRes`). As on RV64 (`SafeJIT.Jit.Intf.Ops`), except: jumps take `hlab` (the target's code offset fits a
`rel32`, as `xwp_jumpToPcIf` does), deoptimizing takes `q < 2 ^ 31` (the stub's offset fits a
`rel32`), and `RETURN` the bound of the epilogue's offset. -/

namespace SafeJIT.X86.Jit
open SafeJIT.Sep SafeJIT.X86.Sep
open Sail Sail.ConcurrencyInterfaceV1 LeanX86
open SafeJIT.Proc (Addr Mem Byte Perm OS)
open SafeJIT.X86
open Iris Iris.BI Iris.ProgramLogic Iris.Std Std

section
variable [G : EngineGS] [HG : HeapGS]
variable {ε : XJEnv} {Φ : Byte → IP} {f : Regs} {ls st : List (BitVec 64)} {pc q : Nat} {s : JS}

/-- `POP`. -/
spec_theorem xwp_POP {v : BitVec 64} (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.POP ((st ++ [v]).length : Int)) ε.i s).2 st.length -∗
      xtyOk s ls (st ++ [v]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `DUP`. -/
spec_theorem xwp_DUP (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hn : 1 ≤ st.length) (hms : st.length < ε.i.fc.maxStack)
    (hs : XStW s) (hV : XVOk ε.i s st.length) (hvt : s.virt = true)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.DUP (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.DUP (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `DUP2`. -/
spec_theorem xwp_DUP2 (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hn : 2 ≤ st.length) (hms : st.length + 1 < ε.i.fc.maxStack)
    (hs : XStW s) (hV : XVOk ε.i s st.length) (hvt : s.virt = true)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.DUP2 (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.DUP2 (st.length : Int)) ε.i s).2 (st.length + 2) -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `GET_LOCAL u` (a pending copy of the local, no code). -/
spec_theorem xwp_GET_LOCAL (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hj : ε.i.fc.u16 (pc + 1) < ls.length)
    (hms : st.length < ε.i.fc.maxStack) (hV : XVOk ε.i s st.length) (hvt : s.virt = true) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_LOCAL (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `SET_LOCAL u` (popping the value). -/
spec_theorem xwp_SET_LOCAL {v : BitVec 64} (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hu : ε.i.fc.u16 (pc + 1) < ls.length) (hs : XStW s)
    (hV : XVOk ε.i s (st ++ [v]).length) (hvt : s.virt = true)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_LOCAL ((st ++ [v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.SET_LOCAL ((st ++ [v]).length : Int)) ε.i s).2 st.length -∗
      xtyOk s ls (st ++ [v]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `GET_GLOBAL u`. -/
spec_theorem xwp_GET_GLOBAL (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hg : ε.i.fc.u16 (pc + 1) < 4096)
    (hms : st.length < ε.i.fc.maxStack) (hs : XStW s) (hV : XVOk ε.i s st.length) (hvt : s.virt = true)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.GET_GLOBAL (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.GET_GLOBAL (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `SET_GLOBAL u` (popping the value). -/
spec_theorem xwp_SET_GLOBAL {v : BitVec 64} (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hg : ε.i.fc.u16 (pc + 1) < 4096) (hs : XStW s)
    (hV : XVOk ε.i s (st ++ [v]).length) (hvt : s.virt = true)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.SET_GLOBAL ((st ++ [v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗
      xjKFP ε Φ (jexec (genInsn pc Sep.Op.SET_GLOBAL ((st ++ [v]).length : Int)) ε.i s).2 st.length -∗
      xtyOk s ls (st ++ [v]) -∗ xjResP ε Φ s.pkind s.parg s.pb f ls (st ++ [v]) -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `CONST u` (a pending constant, no code). -/
spec_theorem xwp_CONST (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hu : ε.i.fc.u16 (pc + 1) < ε.i.fc.nconsts)
    (hms : st.length < ε.i.fc.maxStack) (hV : XVOk ε.i s st.length) (hvt : s.virt = true) :
    ⊢ xjCtx ε Φ -∗ xjKFP ε Φ (jexec (genInsn pc Sep.Op.CONST (st.length : Int)) ε.i s).2 (st.length + 1) -∗
      xtyOk s ls st -∗ xjResP ε Φ s.pkind s.parg s.pb f ls st -∗ ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `JMP t`. -/
spec_theorem xwp_JMP (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hd : ε.i.fc.depthAt (ε.i.fc.u16 (pc + 1)) = st.length)
    (hlab : xjLab ε.i (ε.i.fc.u16 (pc + 1)) < 2 ^ 31) (hs : XStW s)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.JMP (st.length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ ▷ xjKJ ε Φ (ε.i.fc.u16 (pc + 1)) s.head -∗ xtyOk s ls st -∗ xjRes ε Φ ls st -∗
      ▷ VC (G := G) (J := x86Jit) -∗
      WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

/-- `RETURN`: store the result into the frame and leave through the epilogue. -/
spec_theorem xwp_RETURN {v : BitVec 64} (hr : XRegsOk ε f ls) (hrip : f .RIP = jpc ε.B s.buf.length)
    (hls : ls.length = ε.i.fc.nlocals) (hvf : s.virt = false) (hs : XStW s) (hep : s.epilogue = (xjStart ε.i).epilogue)
    (hep2 : s.epilogue < 2 ^ 31)
    (hc : XCF ε.i q s (jexec (genInsn pc Sep.Op.RETURN ((st ++ [v]).length : Int)) ε.i s).2) :
    ⊢ xjCtx ε Φ -∗ xjRes ε Φ ls (st ++ [v]) -∗ WP (AExpr.run f) @ Stuckness.NotStuck; ε.msk {{ Φ }}

end

end SafeJIT.X86.Jit
