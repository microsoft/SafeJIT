/* printf engine. Conversions: d i u x X c s e E %, flags '-' '0', width and
   precision (digits or '*'), length modifiers hh h l ll z. Anything else is
   copied to the output literally. %e is exact: the binary value is turned
   into its full decimal expansion with a big integer and rounded half-even,
   like glibc. */
#include <limits.h>
#include <stdarg.h>
#include <stdint.h>

#include "internal.h"

static void out(sink *o, const char *p, size_t n) {
  if (o->f) {
    __stdio_write(o->f, p, n);
  } else {
    for (size_t i = 0; i < n; i++)
      if (o->len + i + 1 < o->cap) o->buf[o->len + i] = p[i];
  }
  o->len += n;
}

static void pad(sink *o, char c, size_t n) {
  char chunk[32];
  for (int i = 0; i < 32; i++) chunk[i] = c;
  while (n > 0) {
    size_t k = n < 32 ? n : 32;
    out(o, chunk, k);
    n -= k;
  }
}

typedef struct {
  int left, zero;
  size_t width;
  int prec; /* -1: none */
} spec;

/* Emit prefix (sign), zeros, body with width/flags applied. */
static void field(sink *o, const spec *sp, const char *pre, size_t npre, size_t zeros,
                  const char *body, size_t nbody) {
  size_t len = npre + zeros + nbody;
  size_t fill = sp->width > len ? sp->width - len : 0;
  if (!sp->left && !sp->zero) pad(o, ' ', fill);
  out(o, pre, npre);
  if (!sp->left && sp->zero) pad(o, '0', fill);
  pad(o, '0', zeros);
  out(o, body, nbody);
  if (sp->left) pad(o, ' ', fill);
}

static void fmt_int(sink *o, spec *sp, unsigned long long v, int neg, int base, int upper) {
  const char *digits = upper ? "0123456789ABCDEF" : "0123456789abcdef";
  char buf[24];
  size_t n = 0;
  while (v > 0 && n < sizeof buf) {
    buf[sizeof buf - 1 - n] = digits[v % (unsigned)base];
    v /= (unsigned)base;
    n++;
  }
  size_t prec = sp->prec < 0 ? 1 : (size_t)sp->prec;
  size_t zeros = prec > n ? prec - n : 0;
  if (sp->prec >= 0) sp->zero = 0;
  field(o, sp, "-", neg ? 1 : 0, zeros, buf + sizeof buf - n, n);
}

typedef union {
  double d;
  uint64_t u;
} dbits;

/* Decimal digits of the exact value of a double, most significant first.
   A double has at most 767 significant digits; 53+1074 bits * log10(2)
   gives the bound on the integer m*5^1074 (2547 bits, 768 digits). */
#define EDIGITS 780
static char edig[EDIGITS];

static void fmt_e(sink *o, spec *sp, double d, int upper) {
  dbits b;
  b.d = d;
  int neg = (int)(b.u >> 63);
  int be = (int)((b.u >> 52) & 0x7ff);
  uint64_t m = b.u & ((1ull << 52) - 1);
  sp->zero &= be != 0x7ff;
  if (be == 0x7ff) {
    const char *w = m ? (upper ? "NAN" : "nan") : (upper ? "INF" : "inf");
    field(o, sp, "-", (size_t)neg, 0, w, 3);
    return;
  }
  size_t prec = sp->prec < 0 ? 6 : (size_t)sp->prec;
  int e2 = be ? be - 1075 : -1074;
  if (be) m |= 1ull << 52;
  int nd = 0, e10 = 0; /* value = 0.edig[0..nd) * 10^(e10+1) */
  if (m) {
    static bn x;
    __bn_set(&x, m);
    if (e2 >= 0) __bn_shl(&x, (uint32_t)e2);
    else __bn_mulpow(&x, 5, (uint32_t)-e2);
    /* peel off 9 digits at a time from the bottom */
    char tmp[EDIGITS + 9];
    int k = 0;
    while (x.n > 0 && k + 9 <= EDIGITS) {
      uint32_t r = __bn_divsmall(&x, 1000000000u);
      for (int i = 0; i < 9; i++) {
        tmp[k++] = (char)(r % 10);
        r /= 10;
      }
    }
    while (k > 0 && tmp[k - 1] == 0) k--;
    for (int i = 0; i < k; i++) edig[i] = tmp[k - 1 - i];
    nd = k;
    e10 = nd - 1 + (e2 < 0 ? e2 : 0);
    /* round to prec+1 significant digits, half to even */
    if (prec + 1 < (size_t)nd) {
      int p = (int)prec + 1, up;
      if (edig[p] != 5) up = edig[p] > 5;
      else {
        up = edig[p - 1] & 1;
        for (int i = p + 1; i < nd; i++) up |= edig[i] != 0;
      }
      nd = p;
      if (up) {
        int i = p - 1;
        while (i >= 0 && edig[i] == 9) edig[i--] = 0;
        if (i >= 0) edig[i]++;
        else {
          edig[0] = 1; /* 99..9 -> 100..0 */
          e10++;
        }
      }
    }
  }
  char first = (char)('0' + (nd > 0 ? edig[0] : 0));
  char tail[8];
  size_t nt = 0;
  unsigned ue = (unsigned)(e10 < 0 ? -e10 : e10);
  tail[nt++] = upper ? 'E' : 'e';
  tail[nt++] = e10 < 0 ? '-' : '+';
  if (ue >= 100) tail[nt++] = (char)('0' + ue / 100);
  tail[nt++] = (char)('0' + ue / 10 % 10);
  tail[nt++] = (char)('0' + ue % 10);
  size_t len = (size_t)neg + 1 + (prec ? 1 + prec : 0) + nt;
  size_t fill = sp->width > len ? sp->width - len : 0;
  if (!sp->left && !sp->zero) pad(o, ' ', fill);
  out(o, "-", (size_t)neg);
  if (!sp->left && sp->zero) pad(o, '0', fill);
  out(o, &first, 1);
  if (prec) {
    out(o, ".", 1);
    size_t have = nd > 1 ? (size_t)nd - 1 : 0;
    if (have > prec) have = prec;
    for (size_t i = 0; i < have; i++) {
      char c = (char)('0' + edig[i + 1]);
      out(o, &c, 1);
    }
    pad(o, '0', prec - have);
  }
  out(o, tail, nt);
  if (sp->left) pad(o, ' ', fill);
}

/* Parse a decimal number, saturating well below INT_MAX. */
static int parse_num(const char **pp) {
  const char *p = *pp;
  int v = 0;
  for (; *p >= '0' && *p <= '9'; p++)
    if (v < INT_MAX / 10 - 10) v = v * 10 + (*p - '0');
  *pp = p;
  return v;
}

void __fmt(sink *o, const char *fmt, va_list ap) {
  const char *p = fmt;
  while (*p) {
    if (*p != '%') {
      size_t n = 0;
      while (p[n] && p[n] != '%') n++;
      out(o, p, n);
      p += n;
      continue;
    }
    const char *start = p++;
    spec sp = {0, 0, 0, -1};
    for (;; p++) {
      if (*p == '-') sp.left = 1;
      else if (*p == '0') sp.zero = 1;
      else break;
    }
    if (*p == '*') {
      int w = va_arg(ap, int);
      if (w < 0) {
        sp.left = 1;
        w = w == INT_MIN ? INT_MAX : -w;
      }
      sp.width = (size_t)w;
      p++;
    } else {
      sp.width = (size_t)parse_num(&p);
    }
    if (*p == '.') {
      p++;
      if (*p == '*') {
        int pr = va_arg(ap, int);
        sp.prec = pr < 0 ? -1 : pr;
        p++;
      } else {
        sp.prec = parse_num(&p);
      }
    }
    if (sp.left) sp.zero = 0;
    int len = 0; /* 1 hh, 2 h, 3 l, 4 ll, 5 z */
    if (p[0] == 'h' && p[1] == 'h') len = 1, p += 2;
    else if (p[0] == 'h') len = 2, p++;
    else if (p[0] == 'l' && p[1] == 'l') len = 4, p += 2;
    else if (p[0] == 'l') len = 3, p++;
    else if (p[0] == 'z') len = 5, p++;
    char c = *p;
    if (c) p++;
    if (c == 'd' || c == 'i') {
      long long v;
      if (len == 3) v = va_arg(ap, long);
      else if (len == 4) v = va_arg(ap, long long);
      else if (len == 5) v = (long long)va_arg(ap, size_t);
      else v = va_arg(ap, int);
      if (len == 1) v = (signed char)v;
      if (len == 2) v = (short)v;
      unsigned long long mag = v < 0 ? 0ull - (unsigned long long)v : (unsigned long long)v;
      fmt_int(o, &sp, mag, v < 0, 10, 0);
    } else if (c == 'u' || c == 'x' || c == 'X') {
      unsigned long long v;
      if (len == 3) v = va_arg(ap, unsigned long);
      else if (len == 4) v = va_arg(ap, unsigned long long);
      else if (len == 5) v = va_arg(ap, size_t);
      else v = va_arg(ap, unsigned);
      if (len == 1) v = (unsigned char)v;
      if (len == 2) v = (unsigned short)v;
      fmt_int(o, &sp, v, 0, c == 'u' ? 10 : 16, c == 'X');
    } else if (c == 'c') {
      char ch = (char)va_arg(ap, int);
      sp.zero = 0;
      field(o, &sp, "", 0, 0, &ch, 1);
    } else if (c == 's') {
      const char *s = va_arg(ap, const char *);
      if (!s) s = sp.prec < 0 || sp.prec >= 6 ? "(null)" : "";
      size_t n = 0;
      while ((sp.prec < 0 || n < (size_t)sp.prec) && s[n]) n++;
      sp.zero = 0;
      field(o, &sp, "", 0, 0, s, n);
    } else if (c == 'e' || c == 'E') {
      fmt_e(o, &sp, va_arg(ap, double), c == 'E');
    } else if (c == '%') {
      out(o, "%", 1);
    } else {
      out(o, start, (size_t)(p - start)); /* unsupported: copy literally */
    }
  }
}

int vsnprintf(char *restrict buf, size_t cap, const char *restrict fmt, va_list ap) {
  sink o = {NULL, buf, cap, 0};
  __fmt(&o, fmt, ap);
  if (cap > 0) buf[o.len < cap ? o.len : cap - 1] = 0;
  return o.len > INT_MAX ? -1 : (int)o.len;
}

int snprintf(char *restrict buf, size_t cap, const char *restrict fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vsnprintf(buf, cap, fmt, ap);
  va_end(ap);
  return r;
}

int sprintf(char *restrict buf, const char *restrict fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vsnprintf(buf, SIZE_MAX, fmt, ap);
  va_end(ap);
  return r;
}
