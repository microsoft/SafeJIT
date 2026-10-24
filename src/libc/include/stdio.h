#ifndef _JL_STDIO_H
#define _JL_STDIO_H
#include <stdarg.h>
#include <stddef.h>
typedef struct jl_file FILE;
extern FILE *stdin, *stdout, *stderr;
#define EOF (-1)
#define BUFSIZ 4096
#define SEEK_SET 0
#define SEEK_CUR 1
#define SEEK_END 2
#define JL_PF(a, b) __attribute__((format(printf, a, b)))
int vsnprintf(char *restrict buf, size_t cap, const char *restrict fmt, va_list ap);
JL_PF(3, 4) int snprintf(char *restrict buf, size_t cap, const char *restrict fmt, ...);
JL_PF(2, 3) int sprintf(char *restrict buf, const char *restrict fmt, ...);
int vfprintf(FILE *restrict f, const char *restrict fmt, va_list ap);
JL_PF(2, 3) int fprintf(FILE *restrict f, const char *restrict fmt, ...);
JL_PF(1, 2) int printf(const char *restrict fmt, ...);
int fputc(int c, FILE *f);
int putc(int c, FILE *f);
int putchar(int c);
int fputs(const char *restrict s, FILE *restrict f);
int puts(const char *s);
size_t fwrite(const void *restrict p, size_t size, size_t n, FILE *restrict f);
size_t fread(void *restrict p, size_t size, size_t n, FILE *restrict f);
int fflush(FILE *f);
FILE *fopen(const char *restrict path, const char *restrict mode);
int fclose(FILE *f);
int fseek(FILE *f, long off, int whence);
long ftell(FILE *f);
void perror(const char *s);
#undef JL_PF
#endif
