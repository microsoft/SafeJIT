/* Size-class allocator. Memory comes from 64 MiB mmap'ed chunks (bigger
   requests get their own mapping). Each block is preceded by a 16-byte header
   holding the requested size, so realloc knows how much to copy and free knows
   the block's size class. A request of n bytes gets the capacity of its class:
   n rounded up to 16 bytes up to 1 KiB, the next power of two above that.
   free() pushes a block onto the list of its class (linked through the size
   word); malloc() pops from it, or carves fresh memory. Blocks are 16-byte
   aligned and zero-filled: fresh memory from mmap already is, reused blocks
   are cleared. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

#define CHUNK (64ul << 20)
#define HDR 16ul
#define PAGE 4096ul
#define NSMALL 64ul           /* classes 0..64: 16 * k bytes */
#define NBINS (NSMALL + 31ul) /* then 2 KiB, 4 KiB, ..., 2^40 bytes */
#define MAXREQ (1ul << 40)

static uintptr_t cur, end; /* free space of the current chunk is [cur, end) */
static uintptr_t bins[NBINS]; /* free blocks of each class, linked through the header */

/* The class of a request of n <= MAXREQ bytes. */
static inline size_t size_class(size_t n) {
  if (n <= 16 * NSMALL) return (n + 15) / 16;
  size_t c = 32 * NSMALL, k = NSMALL + 1;
  while (c < n) {
    c <<= 1;
    k++;
  }
  return k;
}

/* An out-of-line copy for malloc, so its proof deals with one call instead of
   the inlined branches; free inlines size_class and stays a leaf. free is not
   inlined into realloc, so its proof is reused there. */
static __attribute__((noinline)) size_t size_class_out(size_t n) { return size_class(n); }

/* The capacity of class k. */
static size_t class_cap(size_t k) { return k <= NSMALL ? 16 * k : (32 * NSMALL) << (k - NSMALL - 1); }

static uintptr_t map(size_t n) {
  void *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  return p == MAP_FAILED ? 0 : (uintptr_t)p;
}

void *malloc(size_t n) {
  if (n > MAXREQ) return NULL;
  size_t k = size_class_out(n), cap = class_cap(k);
  uintptr_t p = bins[k];
  if (p) {
    bins[k] = *(uintptr_t *)(p - HDR);
    for (size_t i = 0; i < cap; i += 8) *(uint64_t *)(p + i) = 0;
  } else {
    size_t need = cap + HDR;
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
    p = blk + HDR;
  }
  *(size_t *)(p - HDR) = n;
  return (void *)p;
}

void *calloc(size_t n, size_t size) {
  if (size && n > SIZE_MAX / size) return NULL;
  return malloc(n * size); /* malloc's blocks are zero-filled */
}

void *realloc(void *p, size_t n) {
  if (!p) return malloc(n);
  size_t old = *(size_t *)((uintptr_t)p - HDR);
  if (n <= old) return p;
  void *q = malloc(n);
  if (q) {
    memcpy(q, p, old);
    free(p);
  }
  return q;
}

__attribute__((noinline)) void free(void *q) {
  if (!q) return;
  uintptr_t p = (uintptr_t)q;
  size_t k = size_class(*(size_t *)(p - HDR));
  *(uintptr_t *)(p - HDR) = bins[k];
  bins[k] = p;
}
