/-
libc's `errno`, shared by the architectures: a 4-byte global at `Layout.errno`.
Each architecture states its own `errno_intro`/`errno_open` at the concrete
address.
-/
import SafeJIT.Sep.PtsN
import SafeJIT.Sep.Bytes
import SafeJIT.Sep.Layout

namespace SafeJIT.Sep
open SafeJIT.Proc
open Iris Iris.BI

variable [G : EngineGS] [LY : Layout]

/-- Ownership of `errno`. -/
def errno : IP := iprop(∃ w : BitVec (8 * 4), ptsN LY.errno (.own 1) rwPerm 4 w)

end SafeJIT.Sep
