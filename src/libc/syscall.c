/* System call wrappers, process start/exit and the icache flush hook. */
#include <errno.h>
#include <stdlib.h>
#include <sys/mman.h>
#include <time.h>

#include "internal.h"
#include "sysnr.h"

int errno;

long __syscall(long n, long a0, long a1, long a2, long a3, long a4, long a5) {
#if defined(__x86_64__)
  register long r_rax __asm__("rax") = n;
  register long r_rdi __asm__("rdi") = a0;
  register long r_rsi __asm__("rsi") = a1;
  register long r_rdx __asm__("rdx") = a2;
  register long r_r10 __asm__("r10") = a3;
  register long r_r8 __asm__("r8") = a4;
  register long r_r9 __asm__("r9") = a5;
  __asm__ volatile("syscall"
                   : "+r"(r_rax)
                   : "r"(r_rdi), "r"(r_rsi), "r"(r_rdx), "r"(r_r10), "r"(r_r8), "r"(r_r9)
                   : "rcx", "r11", "memory");
  return r_rax;
#else
  register long r_a7 __asm__("a7") = n;
  register long r_a0 __asm__("a0") = a0;
  register long r_a1 __asm__("a1") = a1;
  register long r_a2 __asm__("a2") = a2;
  register long r_a3 __asm__("a3") = a3;
  register long r_a4 __asm__("a4") = a4;
  register long r_a5 __asm__("a5") = a5;
  __asm__ volatile("ecall"
                   : "+r"(r_a0)
                   : "r"(r_a7), "r"(r_a1), "r"(r_a2), "r"(r_a3), "r"(r_a4), "r"(r_a5)
                   : "memory");
  return r_a0;
#endif
}

long __syscall_ret(long r) {
  if (r < 0 && r > -4096) {
    errno = (int)-r;
    return -1;
  }
  return r;
}

void *mmap(void *addr, size_t len, int prot, int flags, int fd, off_t off) {
  long r = __syscall(SYS_mmap, (long)addr, (long)len, prot, flags, fd, off);
  if (r < 0 && r > -4096) {
    errno = (int)-r;
    return MAP_FAILED;
  }
  /* Linux keeps mmap(NULL, ...) below 2^47 until that range is full, but on Sv57 it then hands
     out addresses up to 2^56.  Give those back. */
  if ((uintptr_t)r + len > __USER_TOP) {
    __syscall(SYS_munmap, r, (long)len, 0, 0, 0, 0);
    errno = ENOMEM;
    return MAP_FAILED;
  }
  return (void *)r;
}

int munmap(void *addr, size_t len) {
  return (int)__syscall_ret(__syscall(SYS_munmap, (long)addr, (long)len, 0, 0, 0, 0));
}

int mprotect(void *addr, size_t len, int prot) {
  return (int)__syscall_ret(__syscall(SYS_mprotect, (long)addr, (long)len, prot, 0, 0, 0));
}

int clock_gettime(clockid_t clk, struct timespec *ts) {
  return (int)__syscall_ret(__syscall(SYS_clock_gettime, clk, (long)ts, 0, 0, 0, 0));
}

#ifdef __riscv
/* Called by __builtin___clear_cache on riscv-linux. */
int __riscv_flush_icache(void *start, void *end, unsigned long flags) {
  long r = __syscall(SYS_riscv_flush_icache, (long)start, (long)end, (long)flags, 0, 0, 0);
  __asm__ volatile("fence.i" ::: "memory");
  return (int)__syscall_ret(r);
}
#endif

void _Exit(int status) {
  for (;;) __syscall(SYS_exit_group, status, 0, 0, 0, 0, 0);
}

void exit(int status) {
  fflush(NULL);
  _Exit(status);
}

void abort(void) {
  fflush(NULL);
  _Exit(134);
}

int main(int argc, char **argv);
void __libc_start(long *sp);

__attribute__((noinline)) void __libc_start_main(long argc, char **argv) {
  exit(main((int)argc, argv));
}

/* Called by _start, on the static stack, with the kernel's initial stack pointer: argc at
   sp[0], then argv[] and NULL.  Linux before 6.6 placed the stack just below 2^56 on Sv57, so
   check that the frame and the argument strings lie below __USER_TOP, reading only memory
   below it. */
void __libc_start(long *sp) {
  uintptr_t top = __USER_TOP;
  if ((uintptr_t)sp > top - 16) _Exit(127);
  long argc = sp[0];
  char **argv = (char **)(sp + 1);
  if ((unsigned long)argc > (top - (uintptr_t)sp) / 8 - 2) _Exit(127);
  for (long i = 0; i < argc; i++) {
    const char *s = argv[i];
    while ((uintptr_t)s < top && *s) s++;
    if ((uintptr_t)s >= top) _Exit(127);
  }
  __libc_start_main(argc, argv);
}
