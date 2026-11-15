import SafeJIT.HoldsLink
import SafeJITX86.Sep.Strlen
import SafeJITX86.Sep.Memcpy
import SafeJITX86.Sep.Memset
import SafeJITX86.Sep.Memcmp
import SafeJITX86.Sep.Strcmp
import SafeJITX86.Sep.Strncmp
import SafeJITX86.Sep.Exit
import SafeJITX86.Sep.LibcSys
import SafeJITX86.Sep.Malloc
import SafeJITX86.Sep.MallocMain
import SafeJITX86.Sep.Free
import SafeJITX86.Sep.Calloc
import SafeJITX86.Sep.Realloc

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
