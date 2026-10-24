/* Bump allocator. Memory comes from 64 MiB mmap'ed chunks (bigger requests
   get their own mapping) and is never reused: free() is a no-op. Each block
   is preceded by a 16-byte header holding the requested size, so realloc
   knows how much to copy. Blocks are 16-byte aligned and, since memory is
   fresh from mmap, always zero-filled. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define CHUNK (64ul << 20)
#define HDR 16ul
#define PAGE 4096ul

static uintptr_t cur, end; /* free space of the current chunk is [cur, end) */

static uintptr_t map(size_t n) {
  void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  return p == MAP_FAILED ? 0 : (uintptr_t)p;
}

void *malloc(size_t n) {
  if (n > SIZE_MAX - HDR - PAGE) return NULL;
  size_t need = ((n + 15) & ~15ul) + HDR;
  uintptr_t blk;
  if (need > CHUNK) {
    blk = map((need + PAGE - 1) & ~(PAGE - 1));
    if (!blk) return NULL;
  } else {
    if (need > end - cur) {
      uintptr_t c = map(CHUNK);
      if (!c) return NULL;
      cur = c;
      end = c + CHUNK;
    }
    blk = cur;
    cur += need;
  }
  *(size_t *)blk = n;
  return (void *)(blk + HDR);
}

void *calloc(size_t n, size_t size) {
  if (size && n > SIZE_MAX / size) return NULL;
  return malloc(n * size); /* never-reused mmap memory is already zero */
}

void *realloc(void *p, size_t n) {
  if (!p) return malloc(n);
  size_t old = *(size_t *)((uintptr_t)p - HDR);
  if (n <= old) return p;
  void *q = malloc(n);
  if (q) memcpy(q, p, old);
  return q;
}

void free(void *p) { (void)p; }
