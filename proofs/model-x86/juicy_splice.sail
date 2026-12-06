// Realisations of sail-x86's harness hooks for a single-threaded Linux process,
// passed to sail with --splice (replacing the model's definitions of the same
// names; the `val`s are the model's own).
//
// The process runs in 64-bit mode at CPL 3 with paging off (CR0.PG = 0, CS.L = 1),
// as sail-x86's user-mode emulator does, so `translate_addr` is the identity and a
// linear address is the process's virtual address.  The address space and its
// protection live in the process language: every access is one memory event of
// Sail's concurrency interface (mem_interface.sail), tagged with its access kind
// (instruction fetch, data), so the process language can check the page's
// protection: X for a fetch, R for a read, W for a write.  A single processor
// needs no single-copy-atomic pieces, so an access is never split.
//
// Hooks the engine never reaches fail an assertion, which the process language
// treats as a crash (no step): proofs must show they are unreachable rather than
// rely on a made-up result.  `syscall` itself is executed by the process language
// at the cycle boundary, before the model's SYSCALL would call `__syscall`.

function read_mem_linear(n, addr, access) = {
  if access == PT_Read then note_data_access(addr, n / 8, false);
  mem_read_event(n, linear_acc(access), translate_addr(addr, access))
}

function write_mem_linear(n, addr, data) = {
  note_data_access(addr, n / 8, true);
  mem_write_event(n, acc_data(), translate_addr(addr, PT_Write), data)
}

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
// backend miscounts its output modules when this file's slice is
// empty ("List.combine").
val juicy_splice_end : unit -> unit
function juicy_splice_end() = ()
