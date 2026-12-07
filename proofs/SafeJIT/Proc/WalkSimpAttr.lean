import Lean
import SafeJIT.Proc.BvRegs

/-- Rewrites used by the `twalk` discharger to normalise Sail idioms before
`bv_decide`/`bv_omega`. -/
register_simp_attr twalk_simp

/-- Conditional rewrites applied by `twalk` to a stuck matcher discriminant;
side conditions go to the discharger. -/
register_simp_attr twalk_rw
