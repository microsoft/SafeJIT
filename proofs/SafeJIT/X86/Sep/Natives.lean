import SafeJIT.X86.SpecParam
import SafeJIT.X86.Sep.NatMath
import SafeJIT.X86.Sep.NatClock
import SafeJIT.X86.Sep.NatPush
import SafeJIT.X86.Sep.NatArray
import SafeJIT.X86.Sep.NatPrint

/-! `nativeFns_spec`: every native function pointer meets `NatSpec`. -/

namespace SafeJIT.X86.Sep
open SafeJIT.Sep
open SafeJIT.Proc (Addr)
open SafeJIT.X86

variable [G : EngineGS] [J : SafeJIT.Sep.JitModel]
variable [SafeJIT.Holds to_string_spec.Stmt] [SafeJIT.Holds fputc_spec.Stmt]
  [SafeJIT.Holds fwrite_spec.Stmt] [SafeJIT.Holds to_number_spec.Stmt]
  [SafeJIT.Holds mk_number_spec.Stmt] [SafeJIT.Holds sqrt_spec.Stmt]
  [SafeJIT.Holds js_error_lit.Stmt] [SafeJIT.Holds array_new_spec.Stmt]
  [SafeJIT.Holds gc_add_spec.Stmt] [SafeJIT.Holds rt_set_elem_spec.Stmt]
  [SafeJIT.Holds clock_gettime_spec.Stmt]

spec_holds nativeFns_spec := by
  simp only [nativeFns, List.mem_cons, List.mem_nil_iff, _root_.or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (nat_print_ns : NatSpec Layout.natPrint)
  · exact (nat_sqrt_ns : NatSpec Layout.natSqrt)
  · exact (nat_floor_ns : NatSpec Layout.natFloor)
  · exact (nat_array_ns : NatSpec Layout.natArray)
  · exact (nat_push_ns : NatSpec Layout.natPush)
  · exact (nat_clock_ns : NatSpec Layout.natClock)

end SafeJIT.X86.Sep
