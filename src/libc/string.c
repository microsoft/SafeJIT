/* String and memory functions: plain byte loops. */
#include <string.h>

void *memcpy(void *restrict d, const void *restrict s, size_t n) {
  unsigned char *dp = d;
  const unsigned char *sp = s;
  for (size_t i = 0; i < n; i++) dp[i] = sp[i];
  return d;
}

void *memmove(void *d, const void *s, size_t n) {
  unsigned char *dp = d;
  const unsigned char *sp = s;
  if ((size_t)dp - (size_t)sp >= n) {
    for (size_t i = 0; i < n; i++) dp[i] = sp[i]; /* forward copy is safe */
  } else {
    for (size_t i = n; i > 0; i--) dp[i - 1] = sp[i - 1];
  }
  return d;
}

void *memset(void *d, int c, size_t n) {
  unsigned char *dp = d;
  for (size_t i = 0; i < n; i++) dp[i] = (unsigned char)c;
  return d;
}

int memcmp(const void *a, const void *b, size_t n) {
  const unsigned char *x = a, *y = b;
  for (size_t i = 0; i < n; i++)
    if (x[i] != y[i]) return x[i] < y[i] ? -1 : 1;
  return 0;
}

size_t strlen(const char *s) {
  size_t n = 0;
  while (s[n]) n++;
  return n;
}

int strcmp(const char *a, const char *b) {
  size_t i = 0;
  while (a[i] && a[i] == b[i]) i++;
  return (unsigned char)a[i] - (unsigned char)b[i];
}

int strncmp(const char *a, const char *b, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (a[i] != b[i]) return (unsigned char)a[i] - (unsigned char)b[i];
    if (!a[i]) return 0;
  }
  return 0;
}

char *strcpy(char *restrict d, const char *restrict s) {
  size_t i = 0;
  while (s[i]) {
    d[i] = s[i];
    i++;
  }
  d[i] = 0;
  return d;
}
