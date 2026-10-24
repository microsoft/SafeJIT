/* Differential tests: src/libc (compiled for the host, symbols prefixed
   jl_) against the host glibc. Usage: difftest MODE SEED N
   Prints "MISMATCH ..." lines and finally "ok MODE <checks>". */
#include <errno.h>
#include <math.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

int jl_snprintf(char *buf, size_t cap, const char *fmt, ...);
double jl_strtod(const char *s, char **end);
long jl_strtol(const char *s, char **end, int base);
unsigned long long jl_strtoull(const char *s, char **end, int base);
int jl_atoi(const char *s);
double jl_fmod(double x, double y);
double jl_floor(double x);
double jl_trunc(double x);
void *jl_memmove(void *d, const void *s, size_t n);
void *jl_memcpy(void *d, const void *s, size_t n);
void *jl_memset(void *d, int c, size_t n);
int jl_memcmp(const void *a, const void *b, size_t n);
size_t jl_strlen(const char *s);
int jl_strcmp(const char *a, const char *b);
int jl_strncmp(const char *a, const char *b, size_t n);
int jl_errno;

/* fmt.c references this for the FILE path, which is not tested here. */
struct jl_file;
void __stdio_write(struct jl_file *f, const char *p, size_t n) { abort(); }

static uint64_t rng_state;
static uint64_t rnd(void) { /* splitmix64 */
  uint64_t z = (rng_state += 0x9e3779b97f4a7c15ull);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
  return z ^ (z >> 31);
}
static int rndn(int n) { return (int)(rnd() % (uint64_t)n); }

static uint64_t bits(double d) { uint64_t u; memcpy(&u, &d, 8); return u; }
static double dbl(uint64_t u) { double d; memcpy(&d, &u, 8); return d; }

static long checks, failures;
static void fail(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  printf("MISMATCH ");
  vprintf(fmt, ap);
  printf("\n");
  va_end(ap);
  if (++failures > 20) exit(1);
}

/* Interesting doubles. */
static double rand_double(void) {
  switch (rndn(10)) {
  case 0: case 1: return dbl(rnd()); /* any bit pattern */
  case 2: return dbl(rnd() & 0x800fffffffffffffull); /* subnormal */
  case 3: { /* near a power of ten */
    char b[32];
    snprintf(b, sizeof b, "1e%d", rndn(640) - 325);
    uint64_t u = bits(strtod(b, 0)) + (uint64_t)(rndn(9) - 4);
    return dbl(u | (rnd() & 1ull << 63));
  }
  case 4: /* short binary fractions: exact decimal ties */
    return ldexp((double)(rnd() % (1u << (rndn(30) + 1))), -rndn(40)) * (rnd() & 1 ? -1 : 1);
  case 5: return (double)(int64_t)(rnd() >> rndn(64)) * (rnd() & 1 ? -1 : 1);
  case 6: { /* small random decimal */
    char b[64];
    snprintf(b, sizeof b, "%d.%de%d", rndn(100000), rndn(100000), rndn(40) - 20);
    return strtod(b, 0);
  }
  case 7: return dbl((rnd() & 0x000fffffffffffffull) | (uint64_t)(rndn(2047)) << 52);
  case 8: { /* special values */
    static const uint64_t sp[] = {0, 1ull << 63, 0x7ff0000000000000ull, 0xfff0000000000000ull,
                                  0x7ff8000000000000ull, 0xfff8000000000000ull, 1, 0x7fefffffffffffffull,
                                  0x0010000000000000ull, 0x000fffffffffffffull, 0x7ff0000000000001ull};
    return dbl(sp[rndn(sizeof sp / sizeof *sp)]);
  }
  default: return dbl(rnd() >> 2 | (uint64_t)rndn(300) << 52); /* tiny */
  }
}

static void check_strtod(const char *s) {
  char *e1, *e2;
  double a = strtod(s, &e1), b = jl_strtod(s, &e2);
  checks++;
  if (bits(a) != bits(b) || e1 != e2)
    fail("strtod \"%.300s\" (len %zu): glibc %a end %td, ours %a end %td", s, strlen(s), a,
         e1 - s, b, e2 - s);
}

static void mode_e(long n) {
  char a[512], b[512];
  for (long i = 0; i < n; i++) {
    double d = rand_double();
    for (int p = 0; p <= 16; p++) {
      int ra = snprintf(a, sizeof a, "%.*e", p, d), rb = jl_snprintf(b, sizeof b, "%.*e", p, d);
      checks++;
      if (ra != rb || strcmp(a, b)) fail("%%.%de of %a: glibc %s ours %s", p, d, a, b);
    }
    /* occasional larger precisions, width, flags, upper case, truncation */
    static const char *fm[] = {"%e", "%E", "%20.3e", "%-20.3e|", "%020.10e", "%.40e", "%.300e", "%3e", "%-3.0e|", "%012e"};
    const char *f = fm[rndn(10)];
    size_t cap = rnd() & 1 ? sizeof a : (size_t)rndn(30);
    int ra = snprintf(a, cap, f, d), rb = jl_snprintf(b, cap, f, d);
    checks++;
    if (ra != rb || (cap && strcmp(a, b))) fail("%s cap %zu of %a: glibc %s ours %s", f, cap, d, a, b);
  }
}

static void mode_strtod_rt(long n) {
  char s[64];
  for (long i = 0; i < n; i++) {
    double d = rand_double();
    for (int p = 0; p <= 17; p++) {
      snprintf(s, sizeof s, "%.*e", p, d);
      if (isnan(d) || isinf(d)) continue;
      check_strtod(s);
    }
  }
}

/* Random decimal strings of varying shape. */
static void rand_decimal(char *s, int maxdig) {
  int k = 0;
  if (rndn(8) == 0) s[k++] = " \t\n"[rndn(3)];
  if (rndn(3) == 0) s[k++] = rndn(2) ? '-' : '+';
  int lz = rndn(4) == 0 ? rndn(30) : 0;
  int nd = 1 + rndn(rndn(4) == 0 ? maxdig : 20);
  int point = rndn(3) == 0 ? -1 : rndn(nd + lz + 1);
  for (int i = 0; i < lz + nd; i++) {
    if (i == point) s[k++] = '.';
    s[k++] = i < lz ? '0' : (char)('0' + rndn(10));
  }
  if (point == lz + nd) s[k++] = '.';
  if (rndn(4)) {
    s[k++] = rndn(2) ? 'e' : 'E';
    if (rndn(2)) s[k++] = rndn(2) ? '-' : '+';
    int r = rndn(10);
    int ex = r < 6 ? rndn(400) : r < 9 ? rndn(2000) : rndn(1000000000);
    k += sprintf(s + k, "%d", ex);
  }
  if (rndn(4) == 0) s[k++] = "x.e+-a "[rndn(7)];
  s[k] = 0;
}

static void mode_strtod_rand(long n) {
  static char s[4096];
  for (long i = 0; i < n; i++) {
    rand_decimal(s, rndn(10) == 0 ? 1500 : 40);
    check_strtod(s);
  }
}

/* Exact midpoints between adjacent doubles (via x87 long double, which
   represents them exactly) printed exactly by glibc, plus perturbations. */
static void mode_strtod_half(long n) {
  static char s[2048], t[2048];
  for (long i = 0; i < n; i++) {
    double d = fabs(rand_double());
    if (isnan(d) || isinf(d) || d == 0x1.fffffffffffffp1023) continue;
    double up = nextafter(d, INFINITY);
    long double mid = ((long double)d + (long double)up) / 2;
    snprintf(s, sizeof s, "%.800Le", mid);
    /* strip trailing zeros of the mantissa */
    char *e = strchr(s, 'e');
    char *z = e;
    while (z[-1] == '0') z--;
    if (z[-1] == '.') z--;
    memmove(z, e, strlen(e) + 1);
    check_strtod(s);
    e = strchr(s, 'e');
    size_t m = (size_t)(e - s);
    /* slightly above: append a 1 digit (possibly after many zeros) */
    int zeros = rndn(4) == 0 ? rndn(1000) : 0;
    snprintf(t, sizeof t, "%.*s%s%.*s1%s", (int)m, s, strchr(s, '.') ? "" : ".", zeros,
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000"
             "0000000000000000000000000000000000000000000000000000000000000000000000000000000",
             e);
    check_strtod(t);
    /* slightly below: decrement the last digit (it is 5) */
    strcpy(t, s);
    if (t[m - 1] >= '1' && t[m - 1] <= '9') {
      t[m - 1]--;
      check_strtod(t);
      /* ... and append 9s */
      snprintf(t + m, sizeof t - m, "%.*s%s", rndn(300),
               "99999999999999999999999999999999999999999999999999999999999999999999999999999999"
               "99999999999999999999999999999999999999999999999999999999999999999999999999999999"
               "99999999999999999999999999999999999999999999999999999999999999999999999999999999"
               "99999999999999999999999999999999999999999999999999999999999999999999999999999999",
               e);
      check_strtod(t);
    }
    /* truncated at a random length */
    int keep = 1 + rndn((int)m);
    snprintf(t, sizeof t, "%.*s%s", keep, s, e);
    check_strtod(t);
  }
}

/* Very long inputs: many digits, many leading zeros, huge exponents. */
static void mode_strtod_long(long n) {
  static char s[40000];
  for (long i = 0; i < n / 20 + 1; i++) {
    int k = 0;
    if (rndn(2)) s[k++] = '-';
    int lz = rndn(3) == 0 ? rndn(5000) : 0;
    for (int j = 0; j < lz; j++) s[k++] = '0';
    if (rndn(2)) s[k++] = '.';
    int nd = rndn(30000);
    int digit = rndn(3);
    for (int j = 0; j < nd; j++)
      s[k++] = digit == 0 ? '0' + rndn(10) : digit == 1 ? (j == 0 ? '1' : '0') : (j < 17 ? '1' : rndn(50) ? '0' : '1');
    if (!strchr(s, '.') && rndn(2)) s[k++] = '.';
    for (int j = rndn(3) ? 0 : rndn(100); j > 0; j--) s[k++] = '0' + rndn(10);
    if (rndn(2)) k += sprintf(s + k, "e%d", ((int)(rnd() % 2000000001) - 1000000000) >> rndn(31));
    s[k] = 0;
    check_strtod(s);
  }
  const char *fixed[] = {"1e999999999", "1e-999999999", "-1e999999999999999999999", "0e999999999",
                         "1e2147483648", "1e-2147483649", "4.9406564584124654e-324",
                         "2.4703282292062327e-324", "2.4703282292062328e-324", "1.7976931348623157e308",
                         "1.7976931348623158e308", "1.797693134862315807e308", "2.2250738585072011e-308",
                         "2.2250738585072012e-308", "0x", "0x1A", "0X1aBc", "-0x10", "0xg", "0x.8",
                         "0x1p3", "0x1.8", "0x" "fffffffffffff800", "0xfffffffffffffc00", "0x20000000000001",
                         "0x20000000000003", "0x8000000000000000000000000000001",
                         "Infinity", "-Infinity", "+Infinityx", "infinity", "inf", "nan", "INFINITY",
                         "1e", "1e+", "1e-x", ".", ".e5", "-.5", "5.", " \v\f\r\n\t1", "00000.00000e5"};
  for (size_t i = 0; i < sizeof fixed / sizeof *fixed; i++) {
    char *e1, *e2;
    double a = strtod(fixed[i], &e1), b = jl_strtod(fixed[i], &e2);
    /* known, intended differences: no inf/nan words, no hex floats */
    int known = strstr(fixed[i], "nf") || strstr(fixed[i], "nan") || strstr(fixed[i], "INF") ||
                !strcmp(fixed[i], "0x.8") || !strcmp(fixed[i], "0x1p3") || !strcmp(fixed[i], "0x1.8");
    checks++;
    if (!known && (bits(a) != bits(b) || e1 != e2))
      fail("strtod \"%s\": glibc %a end %td, ours %a end %td", fixed[i], a, e1 - fixed[i], b, e2 - fixed[i]);
  }
  /* hex integers of every length, correctly rounded */
  for (long i = 0; i < n; i++) {
    char s[200] = "0x";
    int nd = 1 + rndn(rndn(4) ? 20 : 150);
    for (int j = 0; j < nd; j++) s[2 + j] = "0123456789abcdefABCDEF0f8"[rndn(25)];
    s[2 + nd] = rndn(2) ? 'g' : 0;
    s[3 + nd] = 0;
    check_strtod(s);
  }
}

/* Garbage over the strtod alphabet: endptr behaviour on malformed input. */
static void mode_malformed(long n) {
  static const char alpha[] = " +-.eE0123456789xXa";
  char s[24];
  for (long i = 0; i < n; i++) {
    int len = rndn(12);
    for (int j = 0; j < len; j++) s[j] = alpha[rndn(sizeof alpha - 1)];
    s[len] = 0;
    char *p = strstr(s, "0x"), *q = strstr(s, "0X");
    /* glibc hex floats with '.' differ intentionally; skip those */
    if ((p && strchr(p, '.')) || (q && strchr(q, '.'))) continue;
    check_strtod(s);
  }
}

static void mode_fmod(long n) {
  for (long i = 0; i < n; i++) {
    double x = rand_double(), y = rand_double();
    if (rndn(4) == 0) y = ldexp(1.0 + rndn(1000), rndn(200) - 100);
    if (rndn(8) == 0) y = 4294967296.0;
    double a = fmod(x, y), b = jl_fmod(x, y);
    checks++;
    if (bits(a) != bits(b) && !(isnan(a) && isnan(b))) fail("fmod(%a, %a): glibc %a ours %a", x, y, a, b);
    a = floor(x), b = jl_floor(x);
    checks++;
    if (bits(a) != bits(b) && !(isnan(a) && isnan(b))) fail("floor(%a): glibc %a ours %a", x, a, b);
    a = trunc(x), b = jl_trunc(x);
    checks++;
    if (bits(a) != bits(b) && !(isnan(a) && isnan(b))) fail("trunc(%a): glibc %a ours %a", x, a, b);
    double z = ldexp((double)(int64_t)rnd(), -rndn(80)); /* fractional values */
    a = floor(z), b = jl_floor(z);
    checks++;
    if (bits(a) != bits(b)) fail("floor(%a): glibc %a ours %a", z, a, b);
  }
}

/* Random format strings over the supported subset. */
static void mode_printf(long n) {
  static const char *conv[] = {"d", "i", "u", "x", "X", "ld", "lu", "lx", "lld", "llu", "llX",
                               "zu", "zx", "zd", "hd", "hhu", "hx", "c", "s", "%"};
  static const char *strs[] = {"", "a", "hello", "hello world, this is long", NULL};
  char fmt[64], a[256], b[256];
  for (long i = 0; i < n; i++) {
    int k = 0;
    fmt[k++] = 'A';
    fmt[k++] = '%';
    if (rndn(3) == 0) fmt[k++] = '-';
    if (rndn(3) == 0) fmt[k++] = '0';
    int wstar = 0, pstar = 0;
    int w = rndn(4) ? -1 : rndn(25);
    if (rndn(6) == 0) fmt[k++] = '*', wstar = 1;
    else if (w >= 0) k += sprintf(fmt + k, "%d", w);
    if (rndn(3) == 0) {
      fmt[k++] = '.';
      if (rndn(4) == 0) fmt[k++] = '*', pstar = 1;
      else if (rndn(5)) k += sprintf(fmt + k, "%d", rndn(25));
    }
    int c = rndn(sizeof conv / sizeof *conv);
    if (!strcmp(conv[c], "%")) {
      /* glibc requires a bare %%; flags/width give unspecified output */
      k = 1;
      fmt[k++] = '%';
      wstar = pstar = 0;
    }
    k += sprintf(fmt + k, "%sZ", conv[c]);
    fmt[k] = 0;
    int warg = rndn(41) - 20, parg = rndn(41) - 20;
    int64_t v = (int64_t)rnd() >> rndn(64);
    const char *sv = strs[rndn(5)];
    if (conv[c][0] == 's' && !sv && rndn(2)) sv = "x";
    size_t cap = rndn(4) ? sizeof a : (size_t)rndn(20);
    int ra, rb;
#define BOTH(...) (ra = snprintf(a, cap, fmt, __VA_ARGS__), rb = jl_snprintf(b, cap, fmt, __VA_ARGS__))
#define ARGS(x)                                                         \
  do {                                                                  \
    if (wstar && pstar) BOTH(warg, parg, x);                            \
    else if (wstar) BOTH(warg, x);                                      \
    else if (pstar) BOTH(parg, x);                                      \
    else BOTH(x);                                                       \
  } while (0)
#pragma GCC diagnostic ignored "-Wformat-nonliteral"
#pragma GCC diagnostic ignored "-Wformat-security"
    const char *cv = conv[c];
    if (!strcmp(cv, "s")) ARGS(sv);
    else if (!strcmp(cv, "%")) ra = snprintf(a, cap, fmt), rb = jl_snprintf(b, cap, fmt);
    else if (cv[0] == 'l' && cv[1] == 'l') ARGS((long long)v);
    else if (cv[0] == 'l' || cv[0] == 'z') ARGS((long)v);
    else ARGS((int)v);
    checks++;
    if (ra != rb || (cap && strcmp(a, b)))
      fail("fmt \"%s\" w=%d p=%d v=%lld cap %zu: glibc %d \"%s\" ours %d \"%s\"", fmt, warg, parg,
           (long long)v, cap, ra, a, rb, b);
  }
  /* %.*s must not read past the precision */
  char nn[3] = {'a', 'b', 'c'};
  jl_snprintf(b, sizeof b, "%.*s|%.2s", 3, nn, nn);
  checks++;
  if (strcmp(b, "abc|ab")) fail("%%.*s: %s", b);
  /* unknown conversions are copied literally */
  jl_snprintf(b, sizeof b, "%q %5.3y %-k %");
  checks++;
  if (strcmp(b, "%q %5.3y %-k %")) fail("unknown conversion: %s", b);
}

static void mode_strtoint(long n) {
  static const char alpha[] = " +-0123456789abcdefABCDEFxXg";
  char s[48];
  for (long i = 0; i < n; i++) {
    int len = rndn(rndn(4) ? 12 : 40);
    for (int j = 0; j < len; j++) s[j] = rndn(3) ? "0123456789"[rndn(10)] : alpha[rndn(sizeof alpha - 1)];
    s[len] = 0;
    int base = rndn(2) ? 10 : 16;
    char *e1, *e2;
    unsigned long long a = strtoull(s, &e1, base), b = jl_strtoull(s, &e2, base);
    checks++;
    if (a != b || e1 != e2) fail("strtoull(\"%s\", %d): glibc %llu/%td ours %llu/%td", s, base, a, e1 - s, b, e2 - s);
    long la = strtol(s, &e1, base), lb = jl_strtol(s, &e2, base);
    checks++;
    if (la != lb || e1 != e2) fail("strtol(\"%s\", %d): glibc %ld/%td ours %ld/%td", s, base, la, e1 - s, lb, e2 - s);
    checks++;
    if (base == 10 && atoi(s) != jl_atoi(s) && la == (int)la) fail("atoi(\"%s\")", s);
  }
}

static void mode_string(long n) {
  unsigned char x[300], y[300], z[300];
  for (long i = 0; i < n; i++) {
    for (int j = 0; j < 300; j++) x[j] = (unsigned char)(rndn(4) ? 'a' + rndn(3) : rnd());
    memcpy(y, x, 300);
    memcpy(z, x, 300);
    int d = rndn(100), s = rndn(100), len = rndn(150);
    memmove(y + d, y + s, len);
    jl_memmove(z + d, z + s, len);
    checks++;
    if (memcmp(y, z, 300)) fail("memmove d=%d s=%d n=%d", d, s, len);
    int c = rndn(256);
    memset(y + d, c, len), jl_memset(z + d, c, len);
    checks++;
    if (memcmp(y, z, 300)) fail("memset");
    x[299] = y[299] = 0;
    for (int j = 0; j < 299; j++) y[j] = x[j] ? x[j] : 1;
    if (rndn(2)) y[rndn(299)] = (unsigned char)rnd() | 1;
    if (rndn(4)) y[rndn(299)] = 0;
    x[rndn(299)] = 0;
#define SGN(v) ((v) > 0 ? 1 : (v) < 0 ? -1 : 0)
    checks += 4;
    if (SGN(memcmp(x, y, len)) != SGN(jl_memcmp(x, y, len))) fail("memcmp");
    if (SGN(strcmp((char *)x, (char *)y)) != SGN(jl_strcmp((char *)x, (char *)y))) fail("strcmp");
    if (SGN(strncmp((char *)x, (char *)y, len)) != SGN(jl_strncmp((char *)x, (char *)y, len))) fail("strncmp");
    if (strlen((char *)x) != jl_strlen((char *)x)) fail("strlen");
  }
}

int main(int argc, char **argv) {
  if (argc != 4) {
    fprintf(stderr, "usage: difftest MODE SEED N\n");
    return 2;
  }
  const char *m = argv[1];
  rng_state = strtoull(argv[2], 0, 10) * 0x2545f4914f6cdd1dull + (uint64_t)strlen(m);
  long n = atol(argv[3]);
  if (!strcmp(m, "e")) mode_e(n);
  else if (!strcmp(m, "strtod-rt")) mode_strtod_rt(n);
  else if (!strcmp(m, "strtod-rand")) mode_strtod_rand(n);
  else if (!strcmp(m, "strtod-half")) mode_strtod_half(n);
  else if (!strcmp(m, "strtod-long")) mode_strtod_long(n);
  else if (!strcmp(m, "malformed")) mode_malformed(n);
  else if (!strcmp(m, "fmod")) mode_fmod(n);
  else if (!strcmp(m, "printf")) mode_printf(n);
  else if (!strcmp(m, "strtoint")) mode_strtoint(n);
  else if (!strcmp(m, "string")) mode_string(n);
  else {
    fprintf(stderr, "unknown mode %s\n", m);
    return 2;
  }
  printf("ok %s %ld\n", m, checks);
  return failures != 0;
}
