/-
The addresses of the globals the shared models (`Sep/Model/*`) mention.  Each
architecture instantiates `Layout` from its binary's symbols (`Sep/LayoutRV` for
RV64, `SafeJIT.X86.Sep.Layout` for x86).
-/
import SafeJIT.Proc.Mem

namespace SafeJIT.Sep
open SafeJIT.Proc

class Layout where
  /-- `malloc`'s bump pointer, its end, and its free lists -/
  cur : Addr
  end_ : Addr
  bins : Addr
  /-- `vm_prop_names`, `nprops` and `root_shape` -/
  propNames : Addr
  nprops : Addr
  rootShape : Addr
  /-- the collector's globals -/
  gcObjs : Addr
  gcFns : Addr
  gcCount : Addr
  gcLimit : Addr
  gcStk : Addr
  gcN : Addr
  gcCap : Addr
  /-- the entry points of the natives -/
  natPrint : Addr
  natSqrt : Addr
  natFloor : Addr
  natArray : Addr
  natPush : Addr
  natClock : Addr
  /-- libc's `errno` -/
  errno : Addr

end SafeJIT.Sep
