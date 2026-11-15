/-
The addresses of the globals the shared models (`Sep/Model/*`) mention.  Each
architecture instantiates `Layout` from its binary's symbols (`Sep/LayoutRV` for
RV64, `SafeJITX86.Sep.Layout` for x86).
-/
import SafeJIT.Proc.Mem

namespace SafeJIT.Sep
open SafeJIT.Proc

class Layout where
  /-- `malloc`'s bump pointer, its end, and its free lists -/
  cur : Addr
  end_ : Addr
  bins : Addr

end SafeJIT.Sep
