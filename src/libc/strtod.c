/* String to number conversions. strtod is correctly rounded for decimal
   input (exact big-integer division, no floating point arithmetic). */
#include <ctype.h>
#include <errno.h>
#include <limits.h>
#include <stdlib.h>

#include "internal.h"

#define MAXDIG 800 /* any midpoint between doubles has <= 767 significant digits */

static int digit_value(int c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'z') return c - 'a' + 10;
  if (c >= 'A' && c <= 'Z') return c - 'A' + 10;
  return 99;
}

/* Value of num/den rounded to a double, num, den > 0. Restoring division
   producing a 55-56 bit quotient plus a sticky bit. Sizes: num < 10^310
   or den <= 10^1125 (3738 bits); after the shifts both stay below 3850
   bits, within BN_LIMBS. */
static double divide(bn *num, bn *den, int neg) {
  long s = 55 - ((long)__bn_bitlen(num) - (long)__bn_bitlen(den));
  int err = s >= 0 ? __bn_shl(num, (uint32_t)s) : __bn_shl(den, (uint32_t)-s);
  err |= __bn_shl(den, 55);
  if (err) return 0; /* unreachable by the size bounds above */
  uint64_t q = 0;
  for (int i = 55; i >= 0; i--) {
    q <<= 1;
    if (__bn_cmp(num, den) >= 0) {
      __bn_sub(num, den);
      q |= 1;
    }
    if (i > 0) __bn_shr1(den);
  }
  return __make_double(q, -s, num->n != 0, neg);
}

static double from_decimal(const char *dig, int nd, long e10, int neg) {
  /* value = dig[0..nd) * 10^e10, dig[0] != 0 */
  if (nd + e10 > 310) {
    errno = ERANGE;
    return __make_double(1, 5000, 0, neg); /* >= 10^309: inf */
  }
  if (nd + e10 < -324) {
    errno = ERANGE;
    return __make_double(0, 0, 0, neg); /* < 10^-325: rounds to 0 */
  }
  static bn num, den; /* static: keeps the stack frame small */
  __bn_set(&num, 0);
  for (int i = 0; i < nd; i++) __bn_muladd(&num, 10, (uint32_t)dig[i]);
  __bn_set(&den, 1);
  if (e10 >= 0) __bn_mulpow(&num, 10, (uint32_t)e10);
  else __bn_mulpow(&den, 10, (uint32_t)-e10);
  double r = divide(&num, &den, neg);
  if (r == 0 || r - r != 0) errno = ERANGE;
  return r;
}

static int match_infinity(const char *s) {
  const char *w = "Infinity";
  for (int i = 0; i < 8; i++)
    if (s[i] != w[i]) return 0;
  return 1;
}

double strtod(const char *restrict s0, char **restrict end) {
  const char *s = s0;
  while (isspace((unsigned char)*s)) s++;
  int neg = 0;
  if (*s == '+' || *s == '-') neg = *s++ == '-';
  if (match_infinity(s)) {
    if (end) *end = (char *)(s + 8);
    return __make_double(1, 5000, 0, neg);
  }
  if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X') && isxdigit((unsigned char)s[2])) {
    /* hexadecimal integer: keep >= 61 significant bits, rest is sticky */
    s += 2;
    uint64_t q = 0;
    long e2 = 0;
    int sticky = 0;
    for (; isxdigit((unsigned char)*s); s++) {
      int v = digit_value(*s);
      if (q >> 60 == 0) q = q * 16 + (uint64_t)v;
      else {
        sticky |= v != 0;
        if (e2 < 100000) e2 += 4;
      }
    }
    if (end) *end = (char *)s;
    double r = __make_double(q, e2, sticky, neg);
    if (r - r != 0) errno = ERANGE;
    return r;
  }
  static char dig[MAXDIG + 1];
  int nd = 0, any = 0, sticky = 0, point = 0;
  long e10 = 0; /* bounded by the string length, which fits in a long */
  for (;; s++) {
    if (*s == '.' && !point) {
      point = 1;
      continue;
    }
    if (!isdigit((unsigned char)*s)) break;
    int v = *s - '0';
    any = 1;
    if (nd == 0 && v == 0) {
      if (point) e10--; /* leading zero */
    } else if (nd < MAXDIG) {
      dig[nd++] = (char)v;
      if (point) e10--;
    } else {
      sticky |= v != 0;
      if (!point) e10++;
    }
  }
  if (!any) {
    if (end) *end = (char *)s0;
    return 0;
  }
  if (*s == 'e' || *s == 'E') {
    const char *t = s + 1;
    int eneg = 0;
    if (*t == '+' || *t == '-') eneg = *t++ == '-';
    if (isdigit((unsigned char)*t)) {
      long x = 0;
      for (; isdigit((unsigned char)*t); t++)
        if (x < 100000000) x = x * 10 + (*t - '0');
      e10 += eneg ? -x : x;
      s = t;
    }
  }
  if (end) *end = (char *)s;
  if (nd == 0) return __make_double(0, 0, 0, neg);
  if (sticky) {
    /* Stand-in for the dropped nonzero tail: orders the same way against
       every number with <= MAXDIG significant digits. */
    dig[nd++] = 1;
    e10--;
  } else {
    while (dig[nd - 1] == 0) {
      nd--;
      e10++;
    }
  }
  return from_decimal(dig, nd, e10, neg);
}

/* Shared by strtoull/strtol: magnitude saturated at limit. */
static unsigned long long parse_int(const char *s0, char **end, int base, int *neg,
                                    unsigned long long limit, int *ovf) {
  const char *s = s0;
  while (isspace((unsigned char)*s)) s++;
  *neg = 0;
  *ovf = 0;
  if (*s == '+' || *s == '-') *neg = *s++ == '-';
  if ((base == 0 || base == 16) && s[0] == '0' && (s[1] == 'x' || s[1] == 'X') &&
      isxdigit((unsigned char)s[2])) {
    s += 2;
    base = 16;
  } else if (base == 0) {
    base = s[0] == '0' ? 8 : 10;
  }
  unsigned long long v = 0;
  const char *start = s;
  if (base < 2 || base > 36) {
    errno = EINVAL;
    if (end) *end = (char *)s0;
    return 0;
  }
  for (; digit_value(*s) < base; s++) {
    unsigned long long d = (unsigned long long)digit_value(*s);
    if (v > (limit - d) / (unsigned long long)base) *ovf = 1;
    else v = v * (unsigned long long)base + d;
  }
  if (end) *end = (char *)(s == start ? s0 : s);
  if (*ovf) {
    errno = ERANGE;
    return limit;
  }
  return v;
}

unsigned long long strtoull(const char *restrict s, char **restrict end, int base) {
  int neg, ovf;
  unsigned long long v = parse_int(s, end, base, &neg, ULLONG_MAX, &ovf);
  return neg && !ovf ? -v : v;
}

long strtol(const char *restrict s, char **restrict end, int base) {
  int neg, ovf;
  /* allow magnitude LONG_MAX + 1 only for negative numbers */
  unsigned long long v = parse_int(s, end, base, &neg, (unsigned long long)LONG_MAX + 1, &ovf);
  if (!neg) {
    if (v > (unsigned long long)LONG_MAX) {
      errno = ERANGE;
      return LONG_MAX;
    }
    return (long)v;
  }
  if (v == (unsigned long long)LONG_MAX + 1) return LONG_MIN;
  return -(long)v;
}

int atoi(const char *s) { return (int)strtol(s, NULL, 10); }
