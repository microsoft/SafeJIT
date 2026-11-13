/* Runtime: conversions and the generic ("slow path") semantics of every
 * operation. The interpreter calls these for everything that isn't an
 * int fast path, and JIT code calls them when it has no useful type
 * feedback to specialize on. */
#include "js.h"

#include <ctype.h>
#include <math.h>
#include <stdarg.h>
#include <stdlib.h>
#include <time.h>

void js_error(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  fflush(stdout);
  fprintf(stderr, "Uncaught ");
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
  exit(1);
}

void *xmalloc(size_t n) {
  void *p = malloc(n ? n : 1);
  if (!p) {
    fprintf(stderr, "out of memory\n");
    exit(1);
  }
  return p;
}

void *xrealloc(void *p, size_t n) {
  p = realloc(p, n ? n : 1);
  if (!p) {
    fprintf(stderr, "out of memory\n");
    exit(1);
  }
  return p;
}

/* Produce the canonical representation of a number: int32 if possible. */
Value mk_number(double d) {
  if (d >= -2147483648.0 && d <= 2147483647.0) {
    int32_t i = (int32_t)d;
    if ((double)i == d && !(i == 0 && signbit(d))) return mk_int(i);
  }
  return mk_double(d);
}

/* ---------------------------------------------------------------------- */
/* Strings                                                                 */
/* ---------------------------------------------------------------------- */
static String *str_alloc(size_t len) {
  if (len > MAX_STRING_LEN) js_error("RangeError: Invalid string length");
  String *s = xmalloc(sizeof(String) + len + 1);
  s->h.type = OBJ_STRING;
  s->len = (uint32_t)len;
  s->chars[len] = 0;
  return s;
}
static String *str_new(const char *chars, size_t len) {
  String *s = str_alloc(len);
  memcpy(s->chars, chars, len);
  gc_add(&s->h);
  return s;
}
/* The empty string, inlined in `to_string`'s array join. */
static inline __attribute__((always_inline)) String *str_empty(void) {
  String *s = str_alloc(0);
  gc_add(&s->h);
  return s;
}
Value str_value(const char *s, size_t len) { return mk_obj(str_new(s, len)); }
static String *as_string(Value v) { return (String *)as_obj(v); }
static Array *as_array(Value v) { return (Array *)as_obj(v); }

/* Number::toString per ECMA-262: shortest round-tripping digits. */
static void number_to_cstr(double d, char *out) {
  /* Classify by bits, so that the parsing of tmp below is safe whatever the
     floating-point comparisons answer. */
  uint64_t bits;
  memcpy(&bits, &d, 8);
  if ((bits >> 52 & 0x7ff) == 0x7ff) {
    strcpy(out, bits << 12 ? "NaN" : bits >> 63 ? "-Infinity" : "Infinity");
    return;
  }
  if (bits << 1 == 0) { strcpy(out, "0"); return; }
  char tmp[40];
  for (int p = 1; p <= 17; p++) {
    snprintf(tmp, sizeof tmp, "%.*e", p - 1, d);
    if (strtod(tmp, NULL) == d) break;
  }
  /* tmp = [-]D[.DDD]e(+|-)XX */
  char digits[24];
  int k = 0, i = 0;
  char *o = out;
  if (tmp[0] == '-') { *o++ = '-'; i++; }
  for (; tmp[i] != 'e'; i++)
    if (tmp[i] != '.') digits[k++] = tmp[i];
  int n = atoi(tmp + i + 1) + 1; /* position of the decimal point */
  while (k > 1 && digits[k - 1] == '0') k--;
  if (k <= n && n <= 21) {
    memcpy(o, digits, k); o += k;
    for (int j = k; j < n; j++) *o++ = '0';
  } else if (0 < n && n <= 21) {
    memcpy(o, digits, n); o += n;
    *o++ = '.';
    memcpy(o, digits + n, k - n); o += k - n;
  } else if (-6 < n && n <= 0) {
    *o++ = '0'; *o++ = '.';
    for (int j = 0; j < -n; j++) *o++ = '0';
    memcpy(o, digits, k); o += k;
  } else {
    *o++ = digits[0];
    if (k > 1) { *o++ = '.'; memcpy(o, digits + 1, k - 1); o += k - 1; }
    o += sprintf(o, "e%c%d", n - 1 >= 0 ? '+' : '-', abs(n - 1));
  }
  *o = 0;
}

/* Arrays currently being converted by to_string (cycle detection). */
#define MAX_JOIN_DEPTH 1000
static Array *joining[MAX_JOIN_DEPTH];
static int njoining;

String *to_string(Value v) {
  char buf[64];
  if (is_int(v)) {
    snprintf(buf, sizeof buf, "%d", as_int(v));
  } else if (is_double(v)) {
    number_to_cstr(as_double(v), buf);
  } else if (v == V_TRUE) {
    strcpy(buf, "true");
  } else if (v == V_FALSE) {
    strcpy(buf, "false");
  } else if (v == V_NULL) {
    strcpy(buf, "null");
  } else if (v == V_UNDEF) {
    strcpy(buf, "undefined");
  } else {
    Obj *o = as_obj(v);
    switch (o->type) {
    case OBJ_STRING: return (String *)o;
    case OBJ_ARRAY: {
      /* Array.prototype.join(","), with null/undefined as "". Like JS
       * engines, an array that is already being joined (a cycle) joins to
       * "", and too deep nesting is a RangeError. */
      Array *a = (Array *)o;
      for (int i = 0; i < njoining; i++)
        if (joining[i] == a) return str_new("", 0);
      if (njoining == MAX_JOIN_DEPTH) js_error("RangeError: Maximum call stack size exceeded");
      joining[njoining++] = a;
      size_t cap = 64, len = 0;
      char *s = xmalloc(cap);
      for (uint32_t i = 0; i < a->len; i++) {
        String *e = (a->data[i] == V_UNDEF || a->data[i] == V_NULL) ? str_empty()
                                                                    : to_string(a->data[i]);
        if (len + e->len + 1 > MAX_STRING_LEN) js_error("RangeError: Invalid string length");
        while (len + e->len + 2 > cap) s = xrealloc(s, cap *= 2);
        if (i) s[len++] = ',';
        memcpy(s + len, e->chars, e->len);
        len += e->len;
      }
      njoining--;
      String *r = str_new(s, len);
      free(s);
      return r;
    }
    case OBJ_FUNCTION:
      snprintf(buf, sizeof buf, "function %s() { [bytecode] }", ((Function *)o)->name);
      break;
    default: /* OBJ_NATIVE or OBJ_OBJECT (four cases keep this a compare chain) */
      snprintf(buf, sizeof buf, o->type == OBJ_OBJECT ? "[object Object]" : "function %s() { [native code] }",
               ((Native *)o)->name);
      break;
    }
  }
  return str_new(buf, strlen(buf));
}

void print_value(FILE *out, Value v) {
  String *s = to_string(v);
  if (is_string(v)) fputc('"', out);
  fwrite(s->chars, 1, s->len, out);
  if (is_string(v)) fputc('"', out);
}

const char *type_name(Value v) {
  if (is_number(v)) return "number";
  if (is_bool(v)) return "boolean";
  if (v == V_NULL) return "null";
  if (v == V_UNDEF) return "undefined";
  switch (as_obj(v)->type) {
  case OBJ_STRING: return "string";
  case OBJ_ARRAY: return "array";
  default: return as_obj(v)->type == OBJ_OBJECT ? "object" : "function";
  }
}

/* ---------------------------------------------------------------------- */
/* Conversions                                                             */
/* ---------------------------------------------------------------------- */
double to_number(Value v) {
  if (is_number(v)) return num_val(v);
  if (v == V_TRUE) return 1;
  if (v == V_FALSE || v == V_NULL) return 0;
  if (v == V_UNDEF) return NAN;
  Obj *o = as_obj(v);
  if (o->type == OBJ_ARRAY) return to_number(mk_obj(to_string(v)));
  if (o->type != OBJ_STRING) return NAN;
  const char *s = ((String *)o)->chars;
  while (*s == ' ' || *s == '\t' || *s == '\n' || *s == '\r') s++;
  if (!*s) return 0;
  char *end;
  double d;
  if (!strncmp(s, "Infinity", 8)) d = INFINITY, end = (char *)s + 8;
  else if (!strncmp(s, "-Infinity", 9)) d = -INFINITY, end = (char *)s + 9;
  else if (isalpha((unsigned char)s[0]) || (s[0] == '-' && isalpha((unsigned char)s[1])))
    return NAN; /* reject strtod's "inf"/"nan" */
  else d = strtod(s, &end);
  if (end == s) return NAN;
  while (*end == ' ' || *end == '\t' || *end == '\n' || *end == '\r') end++;
  return *end ? NAN : d;
}

static int32_t to_int32(Value v) {
  if (is_int(v)) return as_int(v);
  double d = to_number(v);
  if (d != d || isinf(d)) return 0;
  d = fmod(trunc(d), 4294967296.0);
  if (d < 0) d += 4294967296.0;
  return (int32_t)(uint32_t)d;
}

bool rt_truthy(Value v) {
  if (is_int(v)) return as_int(v) != 0;
  if (is_double(v)) {
    double d = as_double(v);
    return d == d && d != 0;
  }
  if (v == V_TRUE) return true;
  if (v == V_FALSE || v == V_NULL || v == V_UNDEF) return false;
  if (is_string(v)) return as_string(v)->len != 0;
  return true;
}

static bool strict_eq(Value a, Value b) {
  if (is_number(a) && is_number(b)) return num_val(a) == num_val(b);
  if (is_string(a) && is_string(b)) {
    String *x = as_string(a), *y = as_string(b);
    return x->len == y->len && !memcmp(x->chars, y->chars, x->len);
  }
  return a == b;
}

static bool loose_eq(Value a, Value b) {
  bool a_nullish = a == V_NULL || a == V_UNDEF, b_nullish = b == V_NULL || b == V_UNDEF;
  if (a_nullish || b_nullish) return a_nullish && b_nullish;
  if (is_obj(a) && is_obj(b) && !(is_string(a) && is_string(b))) return a == b;
  if (is_string(a) && is_string(b)) return strict_eq(a, b);
  return to_number(a) == to_number(b);
}

/* ---------------------------------------------------------------------- */
/* Generic operations                                                      */
/* ---------------------------------------------------------------------- */
Value rt_binop(int op, Value a, Value b) {
  switch (op) {
  case OP_ADD:
    if (is_string(a) || is_string(b) || is_array(a) || is_array(b) || is_object(a) ||
        is_object(b)) {
      String *x = to_string(a), *y = to_string(b);
      String *r = str_alloc((size_t)x->len + y->len);
      memcpy(r->chars, x->chars, x->len);
      memcpy(r->chars + x->len, y->chars, y->len);
      gc_add(&r->h);
      return mk_obj(r);
    }
    return mk_number(to_number(a) + to_number(b));
  case OP_SUB: return mk_number(to_number(a) - to_number(b));
  case OP_MUL: return mk_number(to_number(a) * to_number(b));
  case OP_DIV: return mk_number(to_number(a) / to_number(b));
  case OP_MOD: return mk_number(fmod(to_number(a), to_number(b)));
  case OP_BAND: return mk_int(to_int32(a) & to_int32(b));
  case OP_BOR: return mk_int(to_int32(a) | to_int32(b));
  case OP_BXOR: return mk_int(to_int32(a) ^ to_int32(b));
  case OP_SHL: return mk_int((int32_t)((uint32_t)to_int32(a) << (to_int32(b) & 31)));
  case OP_SHR: return mk_int(to_int32(a) >> (to_int32(b) & 31));
  case OP_USHR: return mk_number((double)((uint32_t)to_int32(a) >> (to_int32(b) & 31)));
  case OP_LT: case OP_LE: case OP_GT: case OP_GE: {
    int cmp;
    if (is_string(a) && is_string(b)) {
      String *x = as_string(a), *y = as_string(b);
      uint32_t n = x->len < y->len ? x->len : y->len;
      cmp = memcmp(x->chars, y->chars, n);
      if (!cmp) cmp = (x->len > y->len) - (x->len < y->len);
    } else {
      double x = to_number(a), y = to_number(b);
      if (x != x || y != y) return V_FALSE;
      cmp = (x > y) - (x < y);
    }
    switch (op) {
    case OP_LT: return mk_bool(cmp < 0);
    case OP_LE: return mk_bool(cmp <= 0);
    case OP_GT: return mk_bool(cmp > 0);
    default: return mk_bool(cmp >= 0);
    }
  }
  case OP_EQ: return mk_bool(loose_eq(a, b));
  case OP_NE: return mk_bool(!loose_eq(a, b));
  case OP_SEQ: return mk_bool(strict_eq(a, b));
  case OP_SNE: return mk_bool(!strict_eq(a, b));
  }
  js_error("internal error: bad binop %d", op);
}

Value rt_unop(int op, Value a) {
  switch (op) {
  case OP_NEG: return mk_number(-to_number(a));
  case OP_NOT: return mk_bool(!rt_truthy(a));
  case OP_BNOT: return mk_int(~to_int32(a));
  case OP_TONUM: return mk_number(to_number(a));
  case OP_INC: return mk_number(to_number(a) + 1);
  case OP_DEC: return mk_number(to_number(a) - 1);
  }
  js_error("internal error: bad unop %d", op);
}

static bool index_of(Value i, uint32_t *out) {
  if (is_int(i)) {
    *out = (uint32_t)as_int(i);
    return as_int(i) >= 0;
  }
  double d = to_number(i);
  if (d >= 0 && d < 4294967295.0 && d == (double)(uint32_t)d) {
    *out = (uint32_t)d;
    return true;
  }
  return false;
}

Value rt_get_elem(Value a, Value i) {
  uint32_t idx;
  if (is_array(a)) {
    Array *arr = as_array(a);
    return index_of(i, &idx) && idx < arr->len ? arr->data[idx] : V_UNDEF;
  }
  if (is_string(a)) {
    String *s = as_string(a);
    return index_of(i, &idx) && idx < s->len ? str_value(s->chars + idx, 1) : V_UNDEF;
  }
  if (a == V_UNDEF || a == V_NULL) {
    String *k = to_string(i);
    js_error("TypeError: Cannot read properties of %s (reading '%s')", type_name(a), k->chars);
  }
  return V_UNDEF;
}

Value rt_set_elem(Value a, Value i, Value v) {
  uint32_t idx;
  if (!is_array(a)) {
    if (a == V_UNDEF || a == V_NULL)
      js_error("TypeError: Cannot set properties of %s", type_name(a));
    return v; /* silently ignored, like sloppy-mode JS on primitives */
  }
  if (!index_of(i, &idx)) js_error("RangeError: unsupported array index");
  Array *arr = as_array(a);
  if (idx >= arr->len) {
    if (idx >= 100000000) js_error("RangeError: array index too large");
    if (idx >= arr->cap) {
      uint32_t cap = arr->cap ? arr->cap : 4;
      while (cap <= idx) cap *= 2;
      arr->data = xrealloc(arr->data, cap * sizeof(Value));
      arr->cap = cap;
    }
    for (uint32_t j = arr->len; j < idx; j++) arr->data[j] = V_UNDEF;
    arr->len = idx + 1;
  }
  arr->data[idx] = v;
  return v;
}

static Value object_get(Object *o, uint32_t name);

Value rt_get_length(Value a) {
  if (is_array(a)) return mk_int((int32_t)as_array(a)->len);
  if (is_object(a)) return object_get((Object *)as_obj(a), PROP_LENGTH);
  if (is_string(a)) return mk_int((int32_t)as_string(a)->len);
  if (a == V_UNDEF || a == V_NULL)
    js_error("TypeError: Cannot read properties of %s (reading 'length')", type_name(a));
  return V_UNDEF;
}

static Array *array_new(uint32_t len) {
  Array *a = xmalloc(sizeof(Array));
  a->h.type = OBJ_ARRAY;
  a->len = len;
  a->cap = len ? len : 4;
  a->data = xmalloc(a->cap * sizeof(Value));
  for (uint32_t i = 0; i < len; i++) a->data[i] = V_UNDEF;
  return a;
}

Value rt_new_array(Value *elems, int n) {
  Array *a = array_new((uint32_t)n);
  memcpy(a->data, elems, n * sizeof(Value));
  gc_add(&a->h);
  return mk_obj(a);
}

/* ---------------------------------------------------------------------- */
/* Objects and shapes                                                      */
/* ---------------------------------------------------------------------- */
const char *vm_prop_names[MAX_PROPS]; /* vm_init interns "length" first (PROP_LENGTH) */
static int nprops;

int prop_index(const char *name) {
  for (int i = 0; i < nprops; i++)
    if (!strcmp(vm_prop_names[i], name)) return i;
  if (nprops == MAX_PROPS) js_error("too many property names");
  vm_prop_names[nprops] = name;
  return nprops++;
}

static Shape root_shape;

/* The slot of `name` in shape `s`, or -1. */
static int shape_slot(Shape *s, uint32_t name) {
  for (; s->parent; s = s->parent)
    if (s->name == name) return (int)s->nprops - 1;
  return -1;
}

/* The shape after adding `name` (not in `s`) to `s`. */
static Shape *shape_add(Shape *s, uint32_t name) {
  for (Shape *k = s->kids; k; k = k->sibling)
    if (k->name == name) return k;
  Shape *k = xmalloc(sizeof(Shape));
  k->parent = s;
  k->name = name;
  k->nprops = s->nprops + 1;
  k->kids = NULL;
  k->sibling = s->kids;
  s->kids = k;
  return k;
}

Value rt_new_object(void) {
  Object *o = xmalloc(sizeof(Object));
  o->h.type = OBJ_OBJECT;
  o->cap = 4;
  o->shape = &root_shape;
  o->slots = xmalloc(4 * sizeof(Value));
  gc_add(&o->h);
  return mk_obj(o);
}

static Value object_get(Object *o, uint32_t name) {
  int i = shape_slot(o->shape, name);
  return i < 0 ? V_UNDEF : o->slots[i];
}

/* The inline-cache fast paths are here rather than in the interpreter, so
 * they are verified once (the JIT emits its own). */
Value rt_get_prop(Value v, IC *ic) {
  if (is_object(v)) {
    Object *o = (Object *)as_obj(v);
    if (o->shape == ic->shape && !ic->next) return o->slots[ic->slot];
    int i = shape_slot(o->shape, ic->name);
    if (i < 0) return V_UNDEF;
    ic->shape = o->shape;
    ic->slot = (uint32_t)i;
    ic->next = NULL;
    return o->slots[i];
  }
  if (v == V_UNDEF || v == V_NULL)
    js_error("TypeError: Cannot read properties of %s (reading '%s')", type_name(v),
             vm_prop_names[ic->name]);
  return V_UNDEF;
}

Value rt_set_prop(Value v, IC *ic, Value x) {
  if (!is_object(v)) {
    if (v == V_UNDEF || v == V_NULL)
      js_error("TypeError: Cannot set properties of %s (setting '%s')", type_name(v),
               vm_prop_names[ic->name]);
    return x; /* silently ignored, like sloppy-mode JS on primitives */
  }
  Object *o = (Object *)as_obj(v);
  Shape *s = o->shape;
  if (s == ic->shape) {
    o->slots[ic->slot] = x;
    if (ic->next) o->shape = ic->next;
    return x;
  }
  int i = shape_slot(s, ic->name);
  if (i >= 0) {
    o->slots[i] = x;
    ic->shape = s;
    ic->slot = (uint32_t)i;
    ic->next = NULL;
    return x;
  }
  Shape *t = shape_add(s, ic->name);
  if (s->nprops >= o->cap) {
    o->cap *= 2;
    o->slots = xrealloc(o->slots, o->cap * sizeof(Value));
  }
  o->slots[s->nprops] = x;
  o->shape = t;
  /* Only cache adds that need no growth, so the fast path never allocates. */
  if (t->nprops <= 4) {
    ic->shape = s;
    ic->slot = s->nprops;
    ic->next = t;
  }
  return x;
}

/* ---------------------------------------------------------------------- */
/* Natives                                                                 */
/* ---------------------------------------------------------------------- */
static Value arg(Value *args, int argc, int i) { return i < argc ? args[i] : V_UNDEF; }

static Value nat_print(Value *args, int argc) {
  for (int i = 0; i < argc; i++) {
    String *s = to_string(args[i]);
    if (i) fputc(' ', stdout);
    fwrite(s->chars, 1, s->len, stdout);
  }
  fputc('\n', stdout);
  return V_UNDEF;
}
static Value nat_sqrt(Value *args, int argc) { return mk_number(sqrt(to_number(arg(args, argc, 0)))); }
static Value nat_floor(Value *args, int argc) { return mk_number(floor(to_number(arg(args, argc, 0)))); }
static Value nat_array(Value *args, int argc) {
  double n = to_number(arg(args, argc, 0));
  if (argc == 0) n = 0;
  uint32_t len = (uint32_t)n;
  /* len is re-checked as an integer: its bound must not rest on floating point. */
  if (!(n >= 0 && n <= 100000000 && n == len) || len > 100000000)
    js_error("RangeError: Invalid array length");
  Array *a = array_new(len);
  gc_add(&a->h);
  return mk_obj(a);
}
static Value nat_push(Value *args, int argc) {
  Value a = arg(args, argc, 0);
  if (!is_array(a)) js_error("TypeError: push: not an array");
  rt_set_elem(a, mk_int((int32_t)as_array(a)->len), arg(args, argc, 1));
  return mk_int((int32_t)as_array(a)->len);
}
static Value nat_clock(Value *args, int argc) {
  (void)args, (void)argc;
  struct timespec ts;
  clock_gettime(CLOCK_MONOTONIC, &ts);
  return mk_number(ts.tv_sec * 1000.0 + ts.tv_nsec / 1e6);
}

void install_natives(void) {
  static const struct {
    const char *name;
    NativeFn fn;
  } natives[] = {{"print", nat_print}, {"sqrt", nat_sqrt},  {"floor", nat_floor},
                 {"Array", nat_array}, {"push", nat_push},  {"clock", nat_clock}};
  for (size_t i = 0; i < sizeof natives / sizeof *natives; i++) {
    Native *n = xmalloc(sizeof(Native));
    n->h.type = OBJ_NATIVE;
    n->name = natives[i].name;
    n->fn = natives[i].fn;
    vm_globals[global_index(natives[i].name)] = mk_obj(n);
  }
}
