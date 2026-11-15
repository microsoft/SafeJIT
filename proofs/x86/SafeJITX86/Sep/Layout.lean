/-
The x86 binary's `Layout` (the globals of the shared models, `SafeJIT.Sep.Model`).
-/
import SafeJIT.Sep.Layout
import SafeJITX86.Symbols

namespace SafeJIT.X86.Sep

instance x86Layout : SafeJIT.Sep.Layout where
  cur := &cur#64
  end_ := &«end»#64
  bins := &bins#64

end SafeJIT.X86.Sep
