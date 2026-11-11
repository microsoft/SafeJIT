/*
 * A non-moving mark-sweep garbage collector for strings, arrays and objects.
 *
 * Every collectible object is a malloc block, and malloc leaves the word just
 * before a block (p - 8) to its owner. The collector keeps its header there:
 * the next collectible object in `gc_objs`, with the mark in bit 0.
 *
 * Functions, natives and shapes are immortal, so the constants of every function
 * (strings) are roots too: the registry `gc_fns` lists all functions.
 *
 * The collector runs only at the safepoint in vm_call, where every live value
 * is `extra` (the callee), in [vm_stack, top), or in a global (unused globals are undefined, so all
 * MAX_GLOBALS are scanned); nothing else (C locals, registers, JIT code)
 * holds a collectible object across a call.
 */
#include "js.h"

#include <stdlib.h>

typedef struct FnReg {
  Function *fn;
  struct FnReg *next;
} FnReg;

static uintptr_t gc_objs; /* all collectible objects, linked through their header */
static FnReg *gc_fns;  /* all functions */
unsigned long gc_count, gc_limit = 100000; /* objects allocated since the last collection */

static inline uintptr_t *gc_hdr(Obj *o) { return (uintptr_t *)o - 1; }

void gc_add(Obj *o) {
  *gc_hdr(o) = gc_objs;
  gc_objs = (uintptr_t)o;
  gc_count++;
}

void gc_add_fn(Function *fn) {
  FnReg *r = xmalloc(sizeof(FnReg));
  r->fn = fn;
  r->next = gc_fns;
  gc_fns = r;
}

/* The mark stack: marked arrays and objects whose elements are not yet marked. */
static Obj **gc_stk;
static size_t gc_n, gc_cap;

static __attribute__((noinline)) void gc_mark(Value v) {
  if (!is_obj(v)) return;
  Obj *o = as_obj(v);
  if (o->type != OBJ_STRING && o->type != OBJ_ARRAY && o->type != OBJ_OBJECT) return;
  uintptr_t *h = gc_hdr(o);
  if (*h & 1) return;
  *h |= 1;
  if (o->type != OBJ_STRING) {
    if (gc_n == gc_cap) gc_stk = xrealloc(gc_stk, (gc_cap *= 2) * sizeof(Obj *));
    gc_stk[gc_n++] = o;
  }
}

void gc(Value extra, Value *top) {
  gc_cap = 256;
  gc_n = 0;
  gc_stk = xmalloc(gc_cap * sizeof(Obj *));
  gc_mark(extra);
  for (Value *p = vm_stack; p < top; p++) gc_mark(*p);
  for (int i = 0; i < MAX_GLOBALS; i++) gc_mark(vm_globals[i]);
  for (FnReg *r = gc_fns; r; r = r->next)
    for (int i = 0; i < r->fn->nconsts; i++) gc_mark(r->fn->consts[i]);
  while (gc_n) {
    Obj *o = gc_stk[--gc_n];
    if (o->type == OBJ_ARRAY) {
      Array *a = (Array *)o;
      for (uint32_t i = 0; i < a->len; i++) gc_mark(a->data[i]);
    } else {
      Object *b = (Object *)o;
      for (uint32_t i = 0; i < b->shape->nprops; i++) gc_mark(b->slots[i]);
    }
  }
  free(gc_stk);

  unsigned long live = 0;
  uintptr_t *link = &gc_objs;
  for (Obj *o = (Obj *)gc_objs; o;) {
    uintptr_t h = *gc_hdr(o);
    Obj *next = (Obj *)(h & ~(uintptr_t)1);
    if (h & 1) {
      *link = (uintptr_t)o;
      link = gc_hdr(o);
      live++;
    } else {
      if (o->type == OBJ_ARRAY) free(((Array *)o)->data);
      if (o->type == OBJ_OBJECT) free(((Object *)o)->slots);
      free(o);
    }
    o = next;
  }
  *link = 0;
  gc_count = 0;
  gc_limit = 2 * live + 100000;
}
