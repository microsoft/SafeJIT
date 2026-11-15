/-
The RV64 binary's `Layout`.
-/
import SafeJIT.Sep.Layout
import SafeJIT.Symbols

namespace SafeJIT.Sep

instance rvLayout : Layout where
  cur := &cur#64
  end_ := &«end»#64
  bins := &bins#64

end SafeJIT.Sep
