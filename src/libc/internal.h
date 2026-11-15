/* Private interfaces shared between the files of the libc. */
#ifndef _JL_INTERNAL_H
#define _JL_INTERNAL_H
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

long __syscall(long n, long a0, long a1, long a2, long a3, long a4, long a5);
long __syscall_ret(long r); /* -errno -> errno, -1 */

/* Every address safejit uses lies below 2^47: NaN-boxing (js.h) keeps 48-bit pointers, and the
   proofs' memory model needs this bound.  Linux may map memory up to 2^56 on Sv57, so mmap and
   the start-up code check it. */
#define __USER_TOP ((uintptr_t)1 << 47)

/* Unsigned big integers: little-endian 32-bit limbs, d[0..n) valid,
   n == 0 or d[n-1] != 0. 128 limbs = 4096 bits (max needed ~3850). */
#define BN_LIMBS 128
typedef struct {
  uint32_t d[BN_LIMBS];
  int n;
} bn;
void __bn_set(bn *a, uint64_t v);
int __bn_muladd(bn *a, uint32_t m, uint32_t add); /* a = a*m+add; -1 on overflow */
int __bn_mulpow(bn *a, uint32_t base, uint32_t k); /* a *= base^k, base 5 or 10 */
int __bn_shl(bn *a, uint32_t k);                   /* -1 on overflow */
void __bn_shr1(bn *a);
uint32_t __bn_divsmall(bn *a, uint32_t m); /* a /= m (m != 0), returns remainder */
int __bn_cmp(const bn *a, const bn *b);
void __bn_sub(bn *a, const bn *b); /* requires a >= b */
uint32_t __bn_bitlen(const bn *a);

/* Build a double from (q + f) * 2^e2 where 0 <= f < 1 and f > 0 iff
   sticky, rounding to nearest-even. */
double __make_double(uint64_t q, long e2, int sticky, int neg);

/* printf engine: output goes to buf (snprintf) or to f (fprintf). */
typedef struct {
  FILE *f;
  char *buf;
  size_t cap;
  size_t len; /* total length produced so far (may exceed cap) */
} sink;
void __fmt(sink *o, const char *fmt, va_list ap);
void __stdio_write(FILE *f, const char *p, size_t n);
#endif
