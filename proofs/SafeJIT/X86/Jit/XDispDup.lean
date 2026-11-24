import SafeJIT.X86.Jit.XOpSimple

/-! # x86 JIT: the code of `DUP`

With the virtual operand stack, `DUP` is a virtual instruction like `DUP2`: its rule is
`xwp_DUP` (interface `Jit/Intf/XOps.lean`, proof `Jit/XOpSimple.lean`), used by the dispatch.
This module is kept for the module structure. -/
