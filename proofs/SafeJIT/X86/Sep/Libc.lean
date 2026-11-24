import SafeJIT.HoldsLink
import SafeJIT.X86.Sep.Strlen
import SafeJIT.X86.Sep.Memcpy
import SafeJIT.X86.Sep.Memset
import SafeJIT.X86.Sep.Memcmp
import SafeJIT.X86.Sep.Strcmp
import SafeJIT.X86.Sep.Strncmp
import SafeJIT.X86.Sep.Exit
import SafeJIT.X86.Sep.LibcSys
import SafeJIT.X86.Sep.Malloc
import SafeJIT.X86.Sep.MallocMain
import SafeJIT.X86.Sep.Free
import SafeJIT.X86.Sep.Calloc
import SafeJIT.X86.Sep.Realloc

/-! Close the x86 libc specifications, callees first (see `SafeJIT.HoldsLink`). -/

spec_link SafeJIT.X86.Sep.strlen_spec
spec_link SafeJIT.X86.Sep.memcpy_spec
spec_link SafeJIT.X86.Sep.memset_spec
spec_link SafeJIT.X86.Sep.memcmp_spec
spec_link SafeJIT.X86.Sep.strcmp_spec
spec_link SafeJIT.X86.Sep.strncmp_spec
spec_link SafeJIT.X86.Sep.exit_spec
spec_link SafeJIT.X86.Sep.mmap_spec
spec_link SafeJIT.X86.Sep.size_class_spec
spec_link SafeJIT.X86.Sep.malloc_spec
spec_link SafeJIT.X86.Sep.free_spec
spec_link SafeJIT.X86.Sep.calloc_spec
spec_link SafeJIT.X86.Sep.realloc_spec
