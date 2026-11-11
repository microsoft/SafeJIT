/* Bytecode interpreter: the baseline tier.
 *
 * Besides executing bytecode it
 *   1. records type feedback for every operation (fn->feedback[pc]), and
 *   2. decides when to tier up: after `opt.threshold` calls (enter JIT code
 *      at pc 0) or loop back-edges (on-stack replacement at the loop header).
 * When JIT code hits a failed speculation it returns here ("deopt") with
 * the frame's pc/sp set, and we simply keep interpreting from there. */
#include "js.h"

#include <stdlib.h>

Value vm_globals[MAX_GLOBALS];
const char *vm_global_names[MAX_GLOBALS];
int vm_nglobals;
Value *vm_stack, *vm_stack_end;
Options opt = {.jit = true, .threshold = 200, .max_deopts = 8};

static int call_depth;
#define MAX_CALL_DEPTH 20000

int global_index(const char *name) {
  for (int i = 0; i < vm_nglobals; i++)
    if (!strcmp(vm_global_names[i], name)) return i;
  if (vm_nglobals == MAX_GLOBALS) js_error("too many globals");
  vm_global_names[vm_nglobals] = name;
  vm_globals[vm_nglobals] = V_UNDEF;
  return vm_nglobals++;
}

void vm_init(void) {
  vm_stack = xmalloc(STACK_SLOTS * sizeof(Value));
  vm_stack_end = vm_stack + STACK_SLOTS;
  install_natives();
}

/* ---------------------------------------------------------------------- */
/* Feedback                                                                */
/* ---------------------------------------------------------------------- */
static uint8_t type_bits(Value v) {
  if (is_int(v)) return FB_INT;
  if (is_double(v)) return FB_DOUBLE;
  if (is_bool(v)) return FB_BOOL;
  return FB_OTHER;
}

/* Int32 fast path. Fails if the result isn't representable as an int32
 * (overflow, -0, fractions, division by zero). */
static bool int_binop(int op, int32_t x, int32_t y, Value *r) {
  int64_t a = x, b = y, v;
  switch (op) {
  case OP_ADD: v = a + b; break;
  case OP_SUB: v = a - b; break;
  case OP_MUL:
    v = a * b;
    if (v == 0 && (a < 0 || b < 0)) return false; /* -0 */
    break;
  case OP_DIV:
    if (b == 0 || a % b != 0 || (a == 0 && b < 0)) return false;
    v = a / b;
    break;
  case OP_MOD:
    if (b == 0) return false;
    v = a % b;
    if (v == 0 && a < 0) return false; /* -0 */
    break;
  case OP_BAND: v = x & y; break;
  case OP_BOR: v = x | y; break;
  case OP_BXOR: v = x ^ y; break;
  case OP_SHL: v = (int32_t)((uint32_t)x << (y & 31)); break;
  case OP_SHR: v = x >> (y & 31); break;
  case OP_USHR: v = (uint32_t)x >> (y & 31); break;
  case OP_LT: *r = mk_bool(x < y); return true;
  case OP_LE: *r = mk_bool(x <= y); return true;
  case OP_GT: *r = mk_bool(x > y); return true;
  case OP_GE: *r = mk_bool(x >= y); return true;
  case OP_EQ: case OP_SEQ: *r = mk_bool(x == y); return true;
  case OP_NE: case OP_SNE: *r = mk_bool(x != y); return true;
  default: return false;
  }
  if (v != (int32_t)v) return false;
  *r = mk_int((int32_t)v);
  return true;
}

/* ---------------------------------------------------------------------- */
/* Tiering                                                                 */
/* ---------------------------------------------------------------------- */
static void tier_up(Function *fn) {
  if (!opt.jit || fn->no_jit || fn->jit) return;
  fn->jit = jit_compile(fn);
  if (!fn->jit) fn->no_jit = true;
}

static void handle_deopt(Frame *f) {
  Function *fn = f->fn;
  fn->deopts++;
  if (opt.trace_jit) {
    fprintf(stderr, "[jit] deopt #%u in %s at pc %d (%s)\n", fn->deopts, fn->name, f->pc,
            op_names[fn->code[f->pc]]);
  }
  /* Throw the code away; the interpreter will now gather the feedback that
   * would have prevented this deopt, and we recompile later. The old code
   * is intentionally leaked: other activations may still be running it. */
  fn->jit = NULL;
  fn->calls = fn->loops = 0;
  if (fn->deopts >= (uint32_t)opt.max_deopts) {
    fn->no_jit = true;
    if (opt.trace_jit) fprintf(stderr, "[jit] giving up on %s\n", fn->name);
  }
}

/* ---------------------------------------------------------------------- */
/* The interpreter loop                                                    */
/* ---------------------------------------------------------------------- */
static Value run(Frame *f) {
  Function *fn = f->fn;
  const uint8_t *code = fn->code;
  uint8_t *fb = fn->feedback;
  Value *slots = f->slots;
  Value *sp = slots + fn->nlocals + f->sp; /* next free operand slot */
  int pc = f->pc;

  for (;;) {
    int op = code[pc];
    switch (op) {
    case OP_CONST: *sp++ = fn->consts[read_u16(code + pc + 1)]; break;
    case OP_POP: sp--; break;
    case OP_DUP: sp[0] = sp[-1]; sp++; break;
    case OP_DUP2: sp[0] = sp[-2]; sp[1] = sp[-1]; sp += 2; break;
    case OP_GET_LOCAL: *sp++ = slots[read_u16(code + pc + 1)]; break;
    case OP_SET_LOCAL: slots[read_u16(code + pc + 1)] = *--sp; break;
    case OP_GET_GLOBAL: *sp++ = vm_globals[read_u16(code + pc + 1)]; break;
    case OP_SET_GLOBAL: vm_globals[read_u16(code + pc + 1)] = *--sp; break;

    case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_MOD: case OP_BAND:
    case OP_BOR: case OP_BXOR: case OP_SHL: case OP_SHR: case OP_USHR: case OP_LT:
    case OP_LE: case OP_GT: case OP_GE: case OP_EQ: case OP_NE: case OP_SEQ: case OP_SNE: {
      Value b = *--sp, a = sp[-1], r;
      if (is_int(a) && is_int(b)) {
        if (int_binop(op, as_int(a), as_int(b), &r)) {
          fb[pc] |= FB_INT;
        } else {
          fb[pc] |= FB_DOUBLE; /* ints in, non-int out */
          r = rt_binop(op, a, b);
        }
      } else {
        fb[pc] |= type_bits(a) | type_bits(b);
        r = rt_binop(op, a, b);
      }
      sp[-1] = r;
      break;
    }

    case OP_NEG: case OP_NOT: case OP_BNOT: case OP_TONUM: case OP_INC: case OP_DEC: {
      Value a = sp[-1];
      Value r = rt_unop(op, a);
      uint8_t bits = type_bits(a);
      if (bits == FB_INT && op != OP_NOT && !is_int(r)) bits = FB_DOUBLE;
      fb[pc] |= bits;
      sp[-1] = r;
      break;
    }

    case OP_JMP: {
      int target = read_u16(code + pc + 1);
      if (target < pc && opt.jit && !fn->no_jit) {
        /* Loop back-edge: maybe compile, then jump into JIT code (OSR). */
        if (!fn->jit && ++fn->loops >= (uint32_t)opt.threshold) tier_up(fn);
        if (fn->jit && jit_has_entry(fn->jit, target)) {
          f->pc = target;
          f->sp = (int32_t)(sp - slots - fn->nlocals);
          if (opt.trace_jit) fprintf(stderr, "[jit] OSR into %s at pc %d\n", fn->name, target);
          if (jit_enter(fn->jit, f, target) == 0) return f->ret;
          handle_deopt(f);
          pc = f->pc;
          sp = slots + fn->nlocals + f->sp;
          continue;
        }
      }
      pc = target;
      continue;
    }
    case OP_JMP_IF_FALSE: case OP_JMP_IF_TRUE: {
      Value v = *--sp;
      fb[pc] |= type_bits(v);
      if (rt_truthy(v) == (op == OP_JMP_IF_TRUE)) {
        pc = read_u16(code + pc + 1);
        continue;
      }
      break;
    }

    case OP_CALL: {
      int argc = code[pc + 1];
      Value r = vm_call(sp[-argc - 1], sp - argc, argc);
      sp -= argc;
      sp[-1] = r;
      break;
    }
    case OP_RETURN: return sp[-1];

    case OP_NEW_ARRAY: {
      int n = read_u16(code + pc + 1);
      Value a = rt_new_array(sp - n, n);
      sp -= n;
      *sp++ = a;
      break;
    }
    case OP_GET_ELEM: {
      Value i = *--sp, a = sp[-1];
      if (is_array(a) && is_int(i) && (uint32_t)as_int(i) < ((Array *)as_obj(a))->len) {
        fb[pc] |= FB_ARRAY;
        sp[-1] = ((Array *)as_obj(a))->data[as_int(i)];
      } else {
        fb[pc] |= FB_OTHER;
        sp[-1] = rt_get_elem(a, i);
      }
      break;
    }
    case OP_SET_ELEM: {
      Value v = *--sp, i = *--sp, a = sp[-1];
      if (is_array(a) && is_int(i) && (uint32_t)as_int(i) < ((Array *)as_obj(a))->len) {
        fb[pc] |= FB_ARRAY;
        ((Array *)as_obj(a))->data[as_int(i)] = v;
      } else {
        fb[pc] |= FB_OTHER;
        rt_set_elem(a, i, v);
      }
      sp[-1] = v;
      break;
    }
    case OP_GET_LENGTH:
      fb[pc] |= is_array(sp[-1]) ? FB_ARRAY : FB_OTHER;
      sp[-1] = rt_get_length(sp[-1]);
      break;
    case OP_NEW_OBJECT: *sp++ = rt_new_object(); break;
    case OP_GET_PROP: {
      IC *ic = &fn->ics[read_u16(code + pc + 1)];
      Value o = sp[-1];
      if (is_object(o) && ((Object *)as_obj(o))->shape == ic->shape && !ic->next)
        sp[-1] = ((Object *)as_obj(o))->slots[ic->slot];
      else
        sp[-1] = rt_get_prop(o, ic);
      break;
    }
    case OP_SET_PROP: {
      IC *ic = &fn->ics[read_u16(code + pc + 1)];
      Value v = *--sp, o = sp[-1];
      if (is_object(o) && ((Object *)as_obj(o))->shape == ic->shape) {
        Object *obj = (Object *)as_obj(o);
        obj->slots[ic->slot] = v;
        if (ic->next) obj->shape = ic->next;
      } else {
        rt_set_prop(o, ic, v);
      }
      sp[-1] = v;
      break;
    }
    default: js_error("internal error: bad opcode %d", op);
    }
    pc += op_size(op);
  }
}

/* Call `callee` with `argc` arguments located at `args`. The callee's frame
 * is placed right at `args`, so the arguments become its first locals. */
static __attribute__((noinline)) Value vm_call_body(Value callee, Value *args, int argc) {
  if (!is_obj(callee) || (as_obj(callee)->type != OBJ_FUNCTION && as_obj(callee)->type != OBJ_NATIVE))
    js_error("TypeError: %s is not a function", type_name(callee));
  if (as_obj(callee)->type == OBJ_NATIVE) return ((Native *)as_obj(callee))->fn(args, argc);

  Function *fn = (Function *)as_obj(callee);
  if (args + fn->nlocals + fn->max_stack >= vm_stack_end || call_depth >= MAX_CALL_DEPTH)
    js_error("RangeError: Maximum call stack size exceeded");
  for (int i = argc < fn->nparams ? argc : fn->nparams; i < fn->nlocals; i++) args[i] = V_UNDEF;

  Frame f = {fn, args, 0, 0, V_UNDEF};
  Value result;
  call_depth++;
  if (++fn->calls >= (uint32_t)opt.threshold) tier_up(fn);
  if (fn->jit) {
    if (jit_enter(fn->jit, &f, 0) == 0) {
      call_depth--;
      return f.ret;
    }
    handle_deopt(&f);
  }
  result = run(&f);
  call_depth--;
  return result;
}

/* Called from JIT code: callee and arguments are at f->slots[slot...]. The
 * result is stored back by the JIT code into the callee's slot. */
/* The safepoint: every live value is the callee, in [vm_stack, args + argc),
   or reachable from a global. */
__attribute__((noinline)) Value vm_call(Value callee, Value *args, int argc) {
  if (gc_count >= gc_limit) gc(callee, args + argc);
  return vm_call_body(callee, args, argc);
}

Value rt_call(Frame *f, int slot, int argc) {
  return vm_call(f->slots[slot], &f->slots[slot + 1], argc);
}
