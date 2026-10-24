#include "js.h"

#include <stdlib.h>

static void usage(const char *argv0) {
  fprintf(stderr,
          "usage: %s [options] file.js\n"
          "  --no-jit            interpret only\n"
          "  --jit-threshold=N   calls/loop iterations before JIT compiling (default %d)\n"
          "  --max-deopts=N      deopts per function before giving up on it (default %d)\n"
          "  --trace-jit         log compilations, OSR entries and deopts\n"
          "  --dump-jit          print generated RV64 code with feedback per bytecode\n"
          "  --dump-bytecode     print bytecode of every function\n",
          argv0, opt.threshold, opt.max_deopts);
  exit(2);
}

static char *read_file(const char *path) {
  FILE *f = fopen(path, "rb");
  if (!f) {
    perror(path);
    exit(1);
  }
  long n = -1;
  if (fseek(f, 0, SEEK_END) == 0) n = ftell(f);
  if (n < 0 || n > MAX_SOURCE_LEN || fseek(f, 0, SEEK_SET) != 0) {
    fprintf(stderr, "%s: not a regular file or too large\n", path);
    exit(1);
  }
  char *buf = xmalloc((size_t)n + 1);
  if (fread(buf, 1, (size_t)n, f) != (size_t)n) {
    perror(path);
    exit(1);
  }
  buf[n] = 0;
  fclose(f);
  return buf;
}

int main(int argc, char **argv) {
  const char *file = NULL;
  for (int i = 1; i < argc; i++) {
    const char *a = argv[i];
    if (!strcmp(a, "--no-jit")) opt.jit = false;
    else if (!strncmp(a, "--jit-threshold=", 16)) opt.threshold = atoi(a + 16);
    else if (!strncmp(a, "--max-deopts=", 13)) opt.max_deopts = atoi(a + 13);
    else if (!strcmp(a, "--trace-jit")) opt.trace_jit = true;
    else if (!strcmp(a, "--dump-jit")) opt.dump_jit = true;
    else if (!strcmp(a, "--dump-bytecode")) opt.dump_bytecode = true;
    else if (a[0] == '-' || file) usage(argv[0]);
    else file = a;
  }
  if (!file) usage(argv[0]);
  if (opt.jit && !jit_supported()) {
    fprintf(stderr, "warning: not running on RV64, JIT disabled\n");
    opt.jit = false;
  }
  vm_init();
  Function *main_fn = compile_program(read_file(file), file);
  vm_call(mk_obj(main_fn), vm_stack, 0);
  fflush(stdout);
  return 0;
}
