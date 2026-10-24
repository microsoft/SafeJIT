/* Fixed-size unsigned big integers (no heap) and exact double assembly,
   used by the %e formatter and strtod. */
#include "internal.h"

void __bn_set(bn *a, uint64_t v) {
  a->d[0] = (uint32_t)v;
  a->d[1] = (uint32_t)(v >> 32);
  a->n = a->d[1] ? 2 : a->d[0] ? 1 : 0;
}

int __bn_muladd(bn *a, uint32_t m, uint32_t add) {
  uint64_t carry = add;
  for (int i = 0; i < a->n; i++) {
    uint64_t t = (uint64_t)a->d[i] * m + carry;
    a->d[i] = (uint32_t)t;
    carry = t >> 32;
  }
  if (carry) {
    if (a->n >= BN_LIMBS) return -1;
    a->d[a->n++] = (uint32_t)carry;
  }
  while (a->n > 0 && a->d[a->n - 1] == 0) a->n--; /* m == 0 */
  return 0;
}

int __bn_mulpow(bn *a, uint32_t base, uint32_t k) {
  /* 5^13 and 10^9 are the largest powers that fit in 32 bits. */
  uint32_t step = base == 5 ? 13 : 9;
  uint32_t big = base == 5 ? 1220703125u : 1000000000u;
  while (k >= step) {
    if (__bn_muladd(a, big, 0)) return -1;
    k -= step;
  }
  uint32_t m = 1;
  for (uint32_t i = 0; i < k; i++) m *= base;
  return __bn_muladd(a, m, 0);
}

int __bn_shl(bn *a, uint32_t k) {
  if (a->n == 0) return 0;
  uint32_t limbs = k / 32, bits = k % 32;
  int top = a->n - 1 + (int)limbs; /* index of the current top limb after the shift */
  int extra = bits && (a->d[a->n - 1] >> (32 - bits)) != 0;
  if (k / 32 >= BN_LIMBS || top + extra >= BN_LIMBS) return -1;
  if (extra) a->d[top + 1] = a->d[a->n - 1] >> (32 - bits);
  for (int i = a->n - 1; i >= 0; i--) {
    uint32_t lo = (bits && i > 0) ? a->d[i - 1] >> (32 - bits) : 0;
    a->d[i + (int)limbs] = (a->d[i] << bits) | lo;
  }
  for (uint32_t i = 0; i < limbs; i++) a->d[i] = 0;
  a->n = top + 1 + extra;
  return 0;
}

void __bn_shr1(bn *a) {
  for (int i = 0; i < a->n; i++) {
    uint32_t hi = i + 1 < a->n ? a->d[i + 1] << 31 : 0;
    a->d[i] = (a->d[i] >> 1) | hi;
  }
  if (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
}

uint32_t __bn_divsmall(bn *a, uint32_t m) {
  uint64_t r = 0;
  for (int i = a->n - 1; i >= 0; i--) {
    uint64_t t = (r << 32) | a->d[i];
    a->d[i] = (uint32_t)(t / m);
    r = t % m;
  }
  while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
  return (uint32_t)r;
}

int __bn_cmp(const bn *a, const bn *b) {
  if (a->n != b->n) return a->n < b->n ? -1 : 1;
  for (int i = a->n - 1; i >= 0; i--)
    if (a->d[i] != b->d[i]) return a->d[i] < b->d[i] ? -1 : 1;
  return 0;
}

void __bn_sub(bn *a, const bn *b) {
  uint64_t borrow = 0;
  for (int i = 0; i < a->n; i++) {
    uint64_t bi = i < b->n ? b->d[i] : 0;
    uint64_t t = (uint64_t)a->d[i] - bi - borrow;
    a->d[i] = (uint32_t)t;
    borrow = (t >> 32) & 1;
  }
  while (a->n > 0 && a->d[a->n - 1] == 0) a->n--;
}

uint32_t __bn_bitlen(const bn *a) {
  if (a->n == 0) return 0;
  uint32_t top = a->d[a->n - 1], b = 0;
  while (b < 32 && (top >> b) != 0) b++;
  return (uint32_t)(a->n - 1) * 32 + b;
}

static double of_bits(uint64_t u) {
  union {
    uint64_t u;
    double d;
  } b;
  b.u = u;
  return b.d;
}

double __make_double(uint64_t q, long e2, int sticky, int neg) {
  uint64_t sign = neg ? 1ull << 63 : 0;
  if (q == 0) return of_bits(sign); /* callers never pass q == 0 with sticky */
  int bl = 0;
  while (bl < 64 && (q >> bl) != 0) bl++;
  if (e2 > 2000) return of_bits(sign | (0x7ffull << 52));
  if (e2 < -2000) return of_bits(sign);
  long top = bl - 1 + e2; /* exponent of the leading bit */
  long lsb = top - 52;    /* exponent of the last mantissa bit kept */
  if (lsb < -1074) lsb = -1074;
  long shift = lsb - e2;
  uint64_t m;
  if (shift <= 0) {
    /* exact (any sticky fraction is below half an ulp) */
    m = q << -shift;
  } else if (shift > 64) {
    m = 0; /* q < 2^64 <= half an ulp */
  } else {
    uint64_t rem, half;
    if (shift == 64) {
      m = 0;
      rem = q;
      half = 1ull << 63;
    } else {
      m = q >> shift;
      rem = q & ((1ull << shift) - 1);
      half = 1ull << (shift - 1);
    }
    if (rem > half || (rem == half && (sticky || (m & 1)))) m++;
  }
  if (m >> 53) {
    m >>= 1; /* rounding carried to 2^53; the dropped bit is 0 */
    lsb++;
  }
  if (lsb + 1074 >= 2046) return of_bits(sign | (0x7ffull << 52));
  /* Normal: biased exponent lsb+1075 and m has bit 52 set, which adds 1
     to the exponent field. Subnormal: lsb = -1074 and m < 2^52. */
  return of_bits(sign | (((uint64_t)(lsb + 1074) << 52) + m));
}
