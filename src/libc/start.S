/* Process entry. The kernel leaves argc at 0(sp) and argv at 8(sp). We
   switch to a static 64 MiB stack so behaviour doesn't depend on rlimits. */
	.section .text._start, "ax", @progbits
	.globl _start
	.type _start, @function
_start:
	.option push
	.option norelax
	lla	gp, __global_pointer$
	.option pop
	ld	a0, 0(sp)
	addi	a1, sp, 8
	lla	sp, __libc_stack_top
	li	ra, 0
	li	s0, 0
	call	__libc_start_main
1:	j	1b
	.size _start, . - _start

	.section .bss.__libc_stack, "aw", @nobits
	.balign 16
__libc_stack:
	.skip 64 * 1024 * 1024
__libc_stack_top:
	.section .note.GNU-stack, "", @progbits
