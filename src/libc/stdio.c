/* FILE streams. stdout is fully buffered (flushed when the buffer fills,
   on fflush and at exit); stderr is flushed at the end of every call.
   Reading is unbuffered. Up to MAXFILES files may be open via fopen. */
#include <errno.h>
#include <stdio.h>
#include <string.h>

#include "internal.h"

#define SYS_openat 56
#define SYS_close 57
#define SYS_lseek 62
#define SYS_read 63
#define SYS_write 64
#define AT_FDCWD (-100)
#define O_RDONLY 0
#define MAXFILES 8

struct jl_file {
  int fd;
  int used;    /* fopen slot taken */
  int autoflush;
  int err;
  size_t pos;  /* bytes pending in buf */
  char buf[BUFSIZ];
};

static FILE files[3 + MAXFILES] = {
    {0, 1, 0, 0, 0, {0}}, {1, 1, 0, 0, 0, {0}}, {2, 1, 1, 0, 0, {0}}};
FILE *stdin = &files[0], *stdout = &files[1], *stderr = &files[2];

static void flush_buf(FILE *f) {
  size_t done = 0;
  while (done < f->pos && !f->err) {
    long r = __syscall(SYS_write, f->fd, (long)(f->buf + done), (long)(f->pos - done), 0, 0, 0);
    if (r == -EINTR) continue;
    if (r <= 0) f->err = 1; /* give up silently */
    else done += (size_t)r;
  }
  f->pos = 0;
}

/* Kept out of line so that its machine-code proof is reused by its callers. */
__attribute__((noinline)) void __stdio_write(FILE *f, const char *p, size_t n) {
  for (size_t i = 0; i < n; i++) {
    if (f->pos == BUFSIZ) flush_buf(f);
    f->buf[f->pos++] = p[i];
  }
}

static int end_call(FILE *f) {
  if (f->autoflush) flush_buf(f);
  return f->err ? EOF : 0;
}

int fflush(FILE *f) {
  if (!f) {
    flush_buf(stdout);
    flush_buf(stderr);
    return 0;
  }
  flush_buf(f);
  return f->err ? EOF : 0;
}

int vfprintf(FILE *restrict f, const char *restrict fmt, va_list ap) {
  sink o = {f, NULL, 0, 0};
  __fmt(&o, fmt, ap);
  if (end_call(f)) return -1;
  return o.len > 0x7fffffff ? -1 : (int)o.len;
}

int fprintf(FILE *restrict f, const char *restrict fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vfprintf(f, fmt, ap);
  va_end(ap);
  return r;
}

int printf(const char *restrict fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  int r = vfprintf(stdout, fmt, ap);
  va_end(ap);
  return r;
}

int fputc(int c, FILE *f) {
  char ch = (char)c;
  __stdio_write(f, &ch, 1);
  return end_call(f) ? EOF : (unsigned char)c;
}

int putc(int c, FILE *f) { return fputc(c, f); }
int putchar(int c) { return fputc(c, stdout); }

int fputs(const char *restrict s, FILE *restrict f) {
  __stdio_write(f, s, strlen(s));
  return end_call(f);
}

int puts(const char *s) {
  __stdio_write(stdout, s, strlen(s));
  __stdio_write(stdout, "\n", 1);
  return end_call(stdout);
}

size_t fwrite(const void *restrict p, size_t size, size_t n, FILE *restrict f) {
  if (size == 0 || n == 0) return 0;
  if (n > (size_t)-1 / size) return 0;
  __stdio_write(f, p, size * n);
  return end_call(f) ? 0 : n;
}

size_t fread(void *restrict p, size_t size, size_t n, FILE *restrict f) {
  if (size == 0 || n == 0) return 0;
  if (n > (size_t)-1 / size) n = (size_t)-1 / size;
  size_t want = size * n, got = 0;
  while (got < want) {
    size_t chunk = want - got < 0x40000000 ? want - got : 0x40000000;
    long r = __syscall(SYS_read, f->fd, (long)((char *)p + got), (long)chunk, 0, 0, 0);
    if (r == -EINTR) continue;
    if (r < 0) {
      errno = (int)-r;
      f->err = 1;
      break;
    }
    if (r == 0) break;
    got += (size_t)r;
  }
  return got / size;
}

FILE *fopen(const char *restrict path, const char *restrict mode) {
  if (strcmp(mode, "r") && strcmp(mode, "rb")) {
    errno = EINVAL;
    return NULL;
  }
  int slot = -1;
  for (int i = 3; i < 3 + MAXFILES; i++)
    if (!files[i].used) {
      slot = i;
      break;
    }
  if (slot < 0) {
    errno = EMFILE;
    return NULL;
  }
  long fd;
  do fd = __syscall(SYS_openat, AT_FDCWD, (long)path, O_RDONLY, 0, 0, 0);
  while (fd == -EINTR);
  if (__syscall_ret(fd) < 0) return NULL;
  FILE *f = &files[slot];
  f->fd = (int)fd;
  f->used = 1;
  f->autoflush = 0;
  f->err = 0;
  f->pos = 0;
  return f;
}

int fclose(FILE *f) {
  flush_buf(f);
  int r = (int)__syscall_ret(__syscall(SYS_close, f->fd, 0, 0, 0, 0, 0));
  if (f >= &files[3]) f->used = 0;
  return r < 0 || f->err ? EOF : 0;
}

int fseek(FILE *f, long off, int whence) {
  flush_buf(f);
  return __syscall_ret(__syscall(SYS_lseek, f->fd, off, whence, 0, 0, 0)) < 0 ? -1 : 0;
}

long ftell(FILE *f) {
  long r = __syscall_ret(__syscall(SYS_lseek, f->fd, 0, SEEK_CUR, 0, 0, 0));
  return r < 0 ? -1 : r + (long)f->pos;
}

static const char *errmsg(int e) {
  switch (e) {
  case ENOENT: return "No such file or directory";
  case EINTR: return "Interrupted system call";
  case EIO: return "Input/output error";
  case EBADF: return "Bad file descriptor";
  case EAGAIN: return "Resource temporarily unavailable";
  case ENOMEM: return "Cannot allocate memory";
  case EACCES: return "Permission denied";
  case ENOTDIR: return "Not a directory";
  case EISDIR: return "Is a directory";
  case EINVAL: return "Invalid argument";
  case ENFILE: return "Too many open files in system";
  case EMFILE: return "Too many open files";
  case ERANGE: return "Numerical result out of range";
  case ENAMETOOLONG: return "File name too long";
  case ELOOP: return "Too many levels of symbolic links";
  default: return NULL;
  }
}

void perror(const char *s) {
  int e = errno;
  if (s && *s) {
    __stdio_write(stderr, s, strlen(s));
    __stdio_write(stderr, ": ", 2);
  }
  const char *m = errmsg(e);
  if (m) {
    __stdio_write(stderr, m, strlen(m));
    __stdio_write(stderr, "\n", 1);
  } else {
    fprintf(stderr, "Unknown error %d\n", e);
  }
  end_call(stderr);
}
