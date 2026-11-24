import SafeJIT.HoldsLink
import SafeJIT.Proc.WalkSimpAttr
import SafeJIT.Sep.Model.Boot
import SafeJIT.Sep.Model.CompFD
import SafeJIT.Sep.Model.GcSpec
import SafeJIT.Sep.Model.InterpArr
import SafeJIT.Sep.Model.InterpJmp
import SafeJIT.Sep.Model.InterpProp

/-! The arch-neutral part of the development, shared by the RISC-V (`SafeJIT.RV`)
and x86-64 (`SafeJIT.X86`) proofs: the abstract model of the C program
(`SafeJIT.Sep.Model`), the process memory and kernel state, and the results
both binary-level proofs reuse. -/
