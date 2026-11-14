#ifndef _SYS_CACHECTL_H
#define _SYS_CACHECTL_H

/* Make the instruction cache coherent with stores to [start, end) on all harts that
   may run this thread.  Returns 0 on success, -1 (with errno set) on failure. */
int __riscv_flush_icache(void *start, void *end, unsigned long flags);

#endif
