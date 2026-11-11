/*
 * juicy-steak: a tiny JavaScript engine with a RISC-V (RV64) JIT.
 *
 * Pipeline:
 *   source --(compiler.c)--> stack bytecode --(interp.c)--> interpreter
 *                                             (records type feedback)
 *                                     hot? --(jit.c)--> RV64 machine code
 *                                                       (speculates on feedback,
 *                                                        deoptimizes on mismatch)
 */
#ifndef JS_H
#define JS_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

/* ------------------------------------------------------------------------
 * Values: NaN-boxing.
 *
 * Every JS value is 64 bits. Doubles are stored as their raw IEEE bits. All
 * other values live inside the (otherwise unused) negative quiet-NaN space,
 * distinguished by the top 16 bits ("tag"):
 *
 *   tag <  0xFFF9  double            (NaNs are canonicalized to 0x7FF8...)
 *   tag == 0xFFF9  int32             low 32 bits hold the integer
 *   tag == 0xFFFA  special           false=0, true=1, null=2, undefined=3
 *   tag == 0xFFFC  heap object       low 48 bits hold the pointer
 *
 * The JIT relies on this layout: an int check is "(v >> 48) == 0xFFF9",
 * unboxing is "sext.w", and boxing is "zext.w + or INT_BOX".
 * ------------------------------------------------------------------------ */
typedef uint64_t Value;

#define TAG_INT 0xFFF9u
#define TAG_SPECIAL 0xFFFAu
#define TAG_OBJ 0xFFFCu
#define INT_BOX ((uint64_t)TAG_INT << 48)
#define V_FALSE ((uint64_t)TAG_SPECIAL << 48)
#define V_TRUE (V_FALSE | 1)
#define V_NULL (V_FALSE | 2)
#define V_UNDEF (V_FALSE | 3)
#define CANON_NAN 0x7FF8000000000000ull
#define PTR_MASK 0x0000FFFFFFFFFFFFull

static inline unsigned v_tag(Value v) { return (unsigned)(v >> 48); }
static inline bool is_int(Value v) { return v_tag(v) == TAG_INT; }
static inline bool is_double(Value v) { return v_tag(v) < TAG_INT; }
static inline bool is_number(Value v) { return v_tag(v) <= TAG_INT; }
static inline bool is_bool(Value v) { return v == V_TRUE || v == V_FALSE; }
static inline bool is_obj(Value v) { return v_tag(v) == TAG_OBJ; }

static inline Value mk_int(int32_t i) { return INT_BOX | (uint32_t)i; }
static inline int32_t as_int(Value v) { return (int32_t)(uint32_t)v; }
static inline Value mk_bool(bool b) { return b ? V_TRUE : V_FALSE; }
static inline Value mk_double(double d) {
  Value v;
  memcpy(&v, &d, 8);
  /* The integer test alone keeps NaN-boxing sound whatever bits the FPU
     produced; safety does not depend on floating-point semantics. */
  return d != d || v >= INT_BOX ? CANON_NAN : v;
}
static inline double as_double(Value v) {
  double d;
  memcpy(&d, &v, 8);
  return d;
}
static inline double num_val(Value v) { return is_int(v) ? as_int(v) : as_double(v); }

/* ------------------------------------------------------------------------
 * Heap objects. Strings, arrays and objects are garbage collected (gc.c);
 * functions, natives and shapes are immortal. Field offsets of Array are used
 * directly by the JIT.
 * ------------------------------------------------------------------------ */
typedef enum { OBJ_STRING, OBJ_ARRAY, OBJ_FUNCTION, OBJ_NATIVE, OBJ_OBJECT } ObjType;

typedef struct Obj {
  uint32_t type;
} Obj;

typedef struct String {
  Obj h;
  uint32_t len;
  char chars[];
} String;

typedef struct Array {
  Obj h;
  uint32_t len;
  uint32_t cap;
  Value *data;
} Array;

/* A hidden class: the property names of an object, in insertion order, as a
 * path in a tree of shapes. The root shape has no properties; a child adds
 * `name` (an index into vm_prop_names) in slot `nprops - 1`. Shapes are
 * immortal, so a cached shape stays valid forever. */
typedef struct Shape {
  struct Shape *parent; /* NULL for the root */
  uint32_t name;
  uint32_t nprops;
  struct Shape *kids, *sibling; /* the transitions out of this shape */
} Shape;

/* A plain object: its shape and `cap >= shape->nprops` property slots. */
typedef struct Object {
  Obj h;
  uint32_t cap;
  Shape *shape;
  Value *slots;
} Object;

/* An inline cache of a property access site. If an object's shape is `shape`,
 * the property `name` is in `slot`; for a store that adds `name`, `next` is
 * the shape after the add (and `slot == shape->nprops`), else NULL. */
typedef struct IC {
  Shape *shape;
  Shape *next;
  uint32_t name;
  uint32_t slot;
} IC;

typedef Value (*NativeFn)(Value *args, int argc);
typedef struct Native {
  Obj h;
  const char *name;
  NativeFn fn;
} Native;

typedef struct JitCode JitCode;

typedef struct Function {
  Obj h;
  const char *name;
  int nparams;
  int nlocals;   /* params + local variables */
  int max_stack; /* max operand stack depth */
  uint8_t *code;
  int code_len;
  Value *consts;
  int nconsts;

  /* Recorded by the compiler during emission. */
  int16_t *depth;     /* operand stack depth before each insn, -1 for operand bytes */
  uint8_t *is_target; /* 1 if some jump targets this pc */

  /* Profiling / tiering state. */
  uint8_t *feedback; /* per-pc FB_* bits recorded by the interpreter */
  uint32_t calls, loops, deopts;
  JitCode *jit;
  bool no_jit; /* gave up on JIT for this function */

  IC *ics; /* the inline caches of GET_PROP / SET_PROP, indexed by their operand */
  int nics;
} Function;

static inline Obj *as_obj(Value v) { return (Obj *)(uintptr_t)(v & PTR_MASK); }
static inline Value mk_obj(void *p) { return ((uint64_t)TAG_OBJ << 48) | (uintptr_t)p; }
static inline bool is_objtype(Value v, ObjType t) { return is_obj(v) && as_obj(v)->type == t; }
static inline bool is_string(Value v) { return is_objtype(v, OBJ_STRING); }
static inline bool is_array(Value v) { return is_objtype(v, OBJ_ARRAY); }
static inline bool is_object(Value v) { return is_objtype(v, OBJ_OBJECT); }

/* An activation record. Locals and the operand stack live in `slots`
 * (slots[0..nlocals) are locals, then the operand stack). The interpreter and
 * JIT code share this exact layout, which makes both OSR entry and
 * deoptimization trivial: just hand over (pc, sp). */
typedef struct Frame {
  Function *fn;
  Value *slots;
  int32_t pc; /* bytecode pc (valid when handing over between tiers) */
  int32_t sp; /* operand stack depth (ditto) */
  Value ret;
} Frame;

/* ------------------------------------------------------------------------
 * Bytecode. Operands are little-endian u16 (or u8 for CALL).
 * ------------------------------------------------------------------------ */
#define OPCODES(X)                                                             \
  X(CONST, 2)                                                                  \
  X(POP, 0)                                                                    \
  X(DUP, 0)                                                                    \
  X(DUP2, 0)                                                                   \
  X(GET_LOCAL, 2)                                                              \
  X(SET_LOCAL, 2)                                                              \
  X(GET_GLOBAL, 2)                                                             \
  X(SET_GLOBAL, 2)                                                             \
  X(ADD, 0)                                                                    \
  X(SUB, 0)                                                                    \
  X(MUL, 0)                                                                    \
  X(DIV, 0)                                                                    \
  X(MOD, 0)                                                                    \
  X(BAND, 0)                                                                   \
  X(BOR, 0)                                                                    \
  X(BXOR, 0)                                                                   \
  X(SHL, 0)                                                                    \
  X(SHR, 0)                                                                    \
  X(USHR, 0)                                                                   \
  X(LT, 0)                                                                     \
  X(LE, 0)                                                                     \
  X(GT, 0)                                                                     \
  X(GE, 0)                                                                     \
  X(EQ, 0)                                                                     \
  X(NE, 0)                                                                     \
  X(SEQ, 0)                                                                    \
  X(SNE, 0)                                                                    \
  X(NEG, 0)                                                                    \
  X(NOT, 0)                                                                    \
  X(BNOT, 0)                                                                   \
  X(TONUM, 0)                                                                  \
  X(INC, 0)                                                                    \
  X(DEC, 0)                                                                    \
  X(JMP, 2)                                                                    \
  X(JMP_IF_FALSE, 2)                                                           \
  X(JMP_IF_TRUE, 2)                                                            \
  X(CALL, 1)                                                                   \
  X(RETURN, 0)                                                                 \
  X(NEW_ARRAY, 2)                                                              \
  X(GET_ELEM, 0)                                                               \
  X(SET_ELEM, 0)                                                               \
  X(GET_LENGTH, 0)                                                              \
  X(NEW_OBJECT, 0)                                                              \
  X(GET_PROP, 2)                                                                \
  X(SET_PROP, 2)

enum {
#define X(name, n) OP_##name,
  OPCODES(X)
#undef X
      OP__COUNT
};
extern const char *op_names[];
extern const int op_operand_bytes[];
static inline int op_size(int op) { return 1 + op_operand_bytes[op]; }
static inline uint16_t read_u16(const uint8_t *p) { return (uint16_t)(p[0] | (p[1] << 8)); }
static inline bool is_binop(int op) { return op >= OP_ADD && op <= OP_SNE; }
static inline bool is_compare(int op) { return op >= OP_LT && op <= OP_SNE; }

/* Type feedback bits, recorded per bytecode pc by the interpreter. */
enum {
  FB_INT = 1,    /* saw an int32 operand (and an int32 result) */
  FB_DOUBLE = 2, /* saw a double operand, or an int op whose result wasn't int32 */
  FB_BOOL = 4,   /* saw a boolean (only recorded for conditional jumps) */
  FB_ARRAY = 8,  /* element/length access on an array, int index in bounds */
  FB_OTHER = 16, /* anything else: strings, undefined, out-of-bounds, ... */
};

/* ------------------------------------------------------------------------
 * Global VM state and options.
 * ------------------------------------------------------------------------ */
#define MAX_GLOBALS 4096
#define MAX_CODE 65535    /* bytecode bytes per function (u16 jump targets) */
#define MAX_CONSTS 65535  /* constants per function (u16 operands) */
#define MAX_LOCALS 65535  /* locals per function (u16 operands) */
#define MAX_ICS 65535     /* property access sites per function (u16 operands) */
#define MAX_PROPS 4096    /* distinct property names */
#define PROP_LENGTH 0     /* the property id of "length" */
#define MAX_SOURCE_LEN (1L << 30)
#define MAX_STRING_LEN ((1u << 30) - 25) /* like V8 */
#define MAX_DEPTH 30000   /* operand stack depth (fits Function.depth's int16_t) */
#define STACK_SLOTS (1 << 20)

extern Value vm_globals[MAX_GLOBALS];
extern const char *vm_global_names[MAX_GLOBALS];
extern int vm_nglobals;
extern Value *vm_stack, *vm_stack_end;

typedef struct Options {
  bool jit;
  int threshold;  /* calls / loop iterations before compiling */
  int max_deopts; /* per function, before giving up on the JIT */
  bool trace_jit;
  bool dump_jit;
  bool dump_bytecode;
} Options;
extern Options opt;

/* gc.c */
void gc_add(Obj *o);
void gc_add_fn(Function *fn);
void gc(Value extra, Value *top);
extern unsigned long gc_count, gc_limit;

/* compiler.c */
Function *compile_program(const char *src, const char *filename);
int global_index(const char *name);
void disasm_function(FILE *out, Function *fn);
int disasm_insn(FILE *out, Function *fn, int pc);

/* runtime.c */
__attribute__((noreturn, format(printf, 1, 2))) void js_error(const char *fmt, ...);
void *xmalloc(size_t n);
void *xrealloc(void *p, size_t n);
Value mk_number(double d);
Value str_value(const char *s, size_t len);
String *to_string(Value v);
double to_number(Value v);
bool rt_truthy(Value v);
void print_value(FILE *out, Value v);
Value rt_binop(int op, Value a, Value b);
Value rt_unop(int op, Value a);
Value rt_get_elem(Value a, Value i);
Value rt_set_elem(Value a, Value i, Value v);
Value rt_get_length(Value a);
Value rt_new_array(Value *elems, int n);
extern const char *vm_prop_names[MAX_PROPS];
int prop_index(const char *name);
Value rt_new_object(void);
Value rt_get_prop(Value o, IC *ic);
Value rt_set_prop(Value o, IC *ic, Value v);
void install_natives(void);
const char *type_name(Value v);

/* interp.c */
Value vm_call(Value callee, Value *args, int argc);
Value rt_call(Frame *f, int slot, int argc);
void vm_init(void);

/* jit.c */
JitCode *jit_compile(Function *fn);
bool jit_has_entry(JitCode *jc, int pc);
int jit_enter(JitCode *jc, Frame *f, int pc); /* 0 = returned, 1 = deopt */
bool jit_supported(void);

/* rvdisasm.c */
void rv_disasm(FILE *out, uint32_t insn, uint64_t addr);

#endif
