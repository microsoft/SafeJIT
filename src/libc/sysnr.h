/* Linux system call numbers of the syscalls the libc uses. */
#ifndef _JL_SYSNR_H
#define _JL_SYSNR_H
#if defined(__riscv)
#define SYS_openat 56
#define SYS_close 57
#define SYS_lseek 62
#define SYS_read 63
#define SYS_write 64
#define SYS_exit_group 94
#define SYS_clock_gettime 113
#define SYS_munmap 215
#define SYS_mmap 222
#define SYS_mprotect 226
#define SYS_riscv_flush_icache 259
#elif defined(__x86_64__)
#define SYS_read 0
#define SYS_write 1
#define SYS_close 3
#define SYS_lseek 8
#define SYS_mmap 9
#define SYS_mprotect 10
#define SYS_munmap 11
#define SYS_clock_gettime 228
#define SYS_exit_group 231
#define SYS_openat 257
#else
#error "unsupported architecture"
#endif
#endif
