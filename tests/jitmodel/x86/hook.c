/* Appended to a copy of src/x86_64/jit.c: dumps every jit_compile's input and result. */
static void jitmodel_dump(Function *fn, J *j) {
  fprintf(stderr, "JITDT begin %d %d %d %d\n", fn->nlocals, fn->nconsts, fn->max_stack, fn->code_len);
  fprintf(stderr, "JITDT code");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %d", fn->code[i]);
  fprintf(stderr, "\nJITDT depth");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %d", fn->depth[i]);
  fprintf(stderr, "\nJITDT tgts");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %d", fn->is_target[i]);
  fprintf(stderr, "\nJITDT fb");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %d", fn->feedback[i]);
  fprintf(stderr, "\nJITDT consts");
  for (int i = 0; i < fn->nconsts; i++) fprintf(stderr, " %lu", (unsigned long)fn->consts[i]);
  fprintf(stderr, "\nJITDT ics %lu", (unsigned long)(uintptr_t)fn->ics);
  fprintf(stderr, "\nJITDT lf");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %lu", (unsigned long)j->lf[i]);
  fprintf(stderr, "\nJITDT failed %d\nJITDT buf", j->failed);
  for (int i = 0; i < j->len; i++) fprintf(stderr, " %u", j->buf[i]);
  fprintf(stderr, "\nJITDT pcmap");
  for (int i = 0; i < fn->code_len; i++) fprintf(stderr, " %d", j->pc_map[i]);
  fprintf(stderr, "\nJITDT end\n");
}
