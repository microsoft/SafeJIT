/-
The x86 binary's `Layout` (the globals of the shared models, `SafeJIT.Sep.Model`).
-/
import SafeJIT.Sep.Layout
import SafeJIT.X86.Symbols

namespace SafeJIT.X86.Sep

instance x86Layout : SafeJIT.Sep.Layout where
  cur := &cur#64
  end_ := &«end»#64
  bins := &bins#64
  propNames := &vm_prop_names#64
  nprops := &nprops#64
  rootShape := &root_shape#64
  gcObjs := &gc_objs#64
  gcFns := &gc_fns#64
  gcCount := &gc_count#64
  gcLimit := &gc_limit#64
  gcStk := &gc_stk#64
  gcN := &gc_n#64
  gcCap := &gc_cap#64
  natPrint := &nat_print#64
  natSqrt := &nat_sqrt#64
  natFloor := &nat_floor#64
  natArray := &nat_array#64
  natPush := &nat_push#64
  natClock := &nat_clock#64
  errno := &errno#64

end SafeJIT.X86.Sep
