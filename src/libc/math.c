/* Exact floor/trunc/fmod by manipulating IEEE-754 bits; sqrt via fsqrt.d. */
#include <math.h>
#include <stdint.h>

typedef union {
  double d;
  uint64_t u;
} dbits;

static uint64_t bits_of(double x) {
  dbits b;
  b.d = x;
  return b.u;
}
static double of_bits(uint64_t u) {
  dbits b;
  b.u = u;
  return b.d;
}

#define SIGN (1ull << 63)
#define HIDDEN (1ull << 52)

double sqrt(double x) {
#ifdef __riscv
  double r;
  __asm__("fsqrt.d %0, %1" : "=f"(r) : "f"(x));
  return r;
#else
  return __builtin_sqrt(x);
#endif
}

/* Zero the fraction bits below the binary point. ceil_mag rounds the
   magnitude up instead (carrying into the exponent if needed). */
static double round_bits(double x, int ceil_mag) {
  uint64_t u = bits_of(x);
  int e = (int)((u >> 52) & 0x7ff) - 1023;
  if (e >= 52) return x; /* integral, inf or nan */
  if (e < 0) {
    if ((u & ~SIGN) == 0) return x; /* +-0 */
    return of_bits((u & SIGN) | (ceil_mag ? bits_of(1.0) : 0));
  }
  uint64_t mask = (HIDDEN >> e) - 1;
  if ((u & mask) == 0) return x;
  if (ceil_mag) u += mask;
  return of_bits(u & ~mask);
}

double trunc(double x) { return round_bits(x, 0); }
double floor(double x) { return round_bits(x, (bits_of(x) & SIGN) != 0); }

/* Finite nonzero |x| = m * 2^e with m in [2^52, 2^53). */
static void decompose(uint64_t u, uint64_t *m, int *e) {
  int be = (int)((u >> 52) & 0x7ff);
  if (be) {
    *m = (u & (HIDDEN - 1)) | HIDDEN;
    *e = be - 1075;
    return;
  }
  uint64_t mm = u & (HIDDEN - 1);
  int ee = -1074;
  for (int i = 0; i < 52 && mm < HIDDEN; i++) {
    mm <<= 1;
    ee--;
  }
  *m = mm;
  *e = ee;
}

double fmod(double x, double y) {
  uint64_t ux = bits_of(x), uy = bits_of(y);
  uint64_t sx = ux & SIGN, ax = ux & ~SIGN, ay = uy & ~SIGN;
  uint64_t inf = 0x7ffull << 52;
  if (ax > inf) return x;                   /* x nan */
  if (ay > inf) return y;                   /* y nan */
  if (ax == inf || ay == 0) return of_bits(0x7ff8ull << 48); /* invalid */
  if (ay == inf || ax < ay) return x;
  if (ax == ay) return of_bits(sx);
  uint64_t mx, my;
  int ex, ey;
  decompose(ax, &mx, &ex);
  decompose(ay, &my, &ey);
  /* Long division one bit at a time; invariant mx < 2*my. At most 2098
     iterations (exponent range). */
  while (ex > ey) {
    if (mx >= my) mx -= my;
    if (mx == 0) return of_bits(sx);
    mx <<= 1;
    ex--;
  }
  if (mx >= my) mx -= my;
  if (mx == 0) return of_bits(sx);
  /* Result is mx * 2^ey, exactly representable. */
  for (int i = 0; i < 53 && mx < HIDDEN; i++) {
    mx <<= 1;
    ey--;
  }
  if (ey >= -1074) return of_bits(sx | (((uint64_t)(ey + 1074) << 52) + mx));
  return of_bits(sx | (mx >> (-1074 - ey))); /* subnormal; shift is exact */
}
