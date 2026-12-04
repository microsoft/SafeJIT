// Realisations of sail-x86's harness hooks for a single-threaded Linux process,
// passed to sail with --splice (replacing the model's definitions of the same
// names; the `val`s are the model's own).
//
// The process runs in 64-bit mode at CPL 3 with paging off (CR0.PG = 0, CS.L = 1),
// as sail-x86's user-mode emulator does, so `translate_addr` is the identity and a
// linear address is the process's virtual address.  The address space and its
// protection live in the process language: memory goes out as concurrency-
// interface events (juicy_mem.sail).
//
// Hooks the engine never reaches fail an assertion, which the process language
// treats as a crash (no step): proofs must show they are unreachable rather than
// rely on a made-up result.  `syscall` itself is executed by the process language
// at the cycle boundary, before the model's SYSCALL would call `__syscall`.

function read_mem_linear(n, addr, access) = {
  if access == PT_Read then note_data_access(addr, n / 8, false);
  juicy_read(translate_addr(addr, access), access)
}

function write_mem_linear(n, addr, data) = {
  note_data_access(addr, n / 8, true);
  juicy_write(translate_addr(addr, PT_Write), data)
}

// Physical accesses other than read_mem_linear/write_mem_linear's (descriptor
// tables, the TSS, ...), which the engine never makes.  A single-threaded
// process has no other processor to order against, so fences are no-ops.
function __read_mem(_, addr, n) = juicy_read(addr, PT_Read)
function __write_mem(_, addr, n, data) = juicy_write(addr, data)
function __mem_barrier(_) = ()

function __tlb_lookup(_, _) = None()
function __tlb_insert(_, _, _) = ()
function __tlb_flush() = ()

function __ldmxcsr(v) = juicy_MXCSR = v
function __stmxcsr() = juicy_MXCSR
// The floating-point externs are opaque (X86Extras.lean), so the exceptions
// they raise are unknown: any flags, chosen by the process language.
function __simd_fp_take_flags() = undefined

function __check_pending_irq() = -1
function __check_pending_smi() = false

function __syscall(_, _) = assert(false, "juicy: SYSCALL reached the model")
function __software_interrupt(_) = assert(false, "juicy: INT n")
function __wait() = assert(false, "juicy: wait")

function __rdtsc() = { assert(false, "juicy: RDTSC"); sail_zeros(64) }
function __rdrand64() = { assert(false, "juicy: RDRAND"); (sail_zeros(64), bitzero) }
function __rdseed64() = { assert(false, "juicy: RDSEED"); (sail_zeros(64), bitzero) }
function __rdmsr(_) = { assert(false, "juicy: RDMSR"); sail_zeros(64) }
function __wrmsr(_, _) = assert(false, "juicy: WRMSR")
function __read_cr8() = { assert(false, "juicy: CR8"); sail_zeros(4) }
function __write_cr8(_) = assert(false, "juicy: CR8")

function __port_in8(_) = { assert(false, "juicy: IN"); sail_zeros(8) }
function __port_in16(_) = { assert(false, "juicy: IN"); sail_zeros(16) }
function __port_in32(_) = { assert(false, "juicy: IN"); sail_zeros(32) }
function __port_out8(_, _) = assert(false, "juicy: OUT")
function __port_out16(_, _) = assert(false, "juicy: OUT")
function __port_out32(_, _) = assert(false, "juicy: OUT")

// Unused, so sail places it here rather than next to a caller: the Lean
// backend (0.20.2) miscounts its output modules when this file's slice is
// empty ("List.combine").
val juicy_splice_end : unit -> unit
function juicy_splice_end() = ()
