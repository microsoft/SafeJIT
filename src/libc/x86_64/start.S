/* Process entry (x86-64). The kernel leaves argc at 0(%rsp) and argv at
   8(%rsp). We switch to a static 64 MiB stack so behaviour doesn't depend on
   rlimits. */
	.section .text._start, "ax", @progbits
	.globl _start
	.type _start, @function
_start:
	xor	%ebp, %ebp
	mov	(%rsp), %rdi
	lea	8(%rsp), %rsi
	lea	__libc_stack_top(%rip), %rsp
	call	__libc_start_main
1:	jmp	1b
	.size _start, . - _start

	.section .bss.__libc_stack, "aw", @nobits
	.balign 16
__libc_stack:
	.skip 64 * 1024 * 1024
__libc_stack_top:
	.section .note.GNU-stack, "", @progbits
