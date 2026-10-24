/* Lexer + single-pass compiler from JavaScript source to stack bytecode.
 *
 * Supported subset: numbers, strings, booleans, null, undefined, arrays;
 * var/let/const, function declarations (top-level only, no closures),
 * if/else, while, for, break, continue, return, the usual operators
 * (arithmetic, bitwise, comparison, logical, ternary, assignment, ++/--),
 * calls, a[i], a.length. */
#include "js.h"

#include <ctype.h>
#include <stdarg.h>
#include <stdlib.h>

const char *op_names[] = {
#define X(name, n) #name,
    OPCODES(X)
#undef X
};
const int op_operand_bytes[] = {
#define X(name, n) n,
    OPCODES(X)
#undef X
};

/* ======================================================================
 * Lexer
 * ==================================================================== */
enum { TK_EOF, TK_NUM, TK_STR, TK_IDENT, TK_PUNCT };

typedef struct Token {
  int kind;
  const char *start;
  int len;
  int line;
  double num;
  char *str; /* decoded string literal */
  int str_len;
} Token;

static const char *puncts[] = {
    ">>>=", "===", "!==", ">>>", "<<=", ">>=", "==", "!=", "<=", ">=", "&&", "||", "++", "--",
    "+=",   "-=",  "*=",  "/=",  "%=",  "&=",  "|=", "^=", "<<", ">>", "{",  "}",  "(",  ")",
    "[",    "]",   ";",   ",",   ".",   "+",   "-",  "*",  "/",  "%",  "<",  ">",  "=",  "!",
    "&",    "|",   "^",   "~",   "?",   ":",   NULL};

typedef struct Lexer {
  const char *src, *p, *filename;
  int line;
} Lexer;

static const char *cur_filename;
static int cur_line;

__attribute__((noreturn, format(printf, 1, 2))) static void syntax_error(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  fprintf(stderr, "%s:%d: SyntaxError: ", cur_filename, cur_line);
  vfprintf(stderr, fmt, ap);
  fputc('\n', stderr);
  va_end(ap);
  exit(1);
}

static Token lex(Lexer *l) {
  for (;;) {
    while (isspace((unsigned char)*l->p)) {
      if (*l->p == '\n') l->line++;
      l->p++;
    }
    if (l->p[0] == '/' && l->p[1] == '/') {
      while (*l->p && *l->p != '\n') l->p++;
    } else if (l->p[0] == '/' && l->p[1] == '*') {
      l->p += 2;
      while (*l->p && !(l->p[0] == '*' && l->p[1] == '/')) {
        if (*l->p == '\n') l->line++;
        l->p++;
      }
      if (*l->p) l->p += 2;
    } else {
      break;
    }
  }
  Token t = {0};
  t.start = l->p;
  t.line = cur_line = l->line;
  char c = *l->p;
  if (!c) {
    t.kind = TK_EOF;
    return t;
  }
  if (isdigit((unsigned char)c) || (c == '.' && isdigit((unsigned char)l->p[1]))) {
    char *end;
    if (c == '0' && (l->p[1] == 'x' || l->p[1] == 'X'))
      t.num = (double)strtoull(l->p + 2, &end, 16);
    else
      t.num = strtod(l->p, &end);
    t.kind = TK_NUM;
    l->p = end;
  } else if (isalpha((unsigned char)c) || c == '_' || c == '$') {
    while (isalnum((unsigned char)*l->p) || *l->p == '_' || *l->p == '$') l->p++;
    t.kind = TK_IDENT;
  } else if (c == '"' || c == '\'') {
    char q = *l->p++;
    /* The literal can't be longer than the rest of its line. */
    size_t max = 0;
    while (l->p[max] && l->p[max] != '\n') max++;
    char *buf = xmalloc(max + 1);
    int n = 0;
    while (*l->p != q) {
      if (!*l->p || *l->p == '\n') syntax_error("unterminated string");
      char ch = *l->p++;
      if (ch == '\\') {
        if (!*l->p || *l->p == '\n') syntax_error("unterminated string");
        ch = *l->p++;
        switch (ch) {
        case 'n': ch = '\n'; break;
        case 't': ch = '\t'; break;
        case 'r': ch = '\r'; break;
        case '0': ch = '\0'; break;
        default: break; /* \\ \" \' and anything else: literal */
        }
      }
      buf[n++] = ch;
    }
    l->p++;
    buf[n] = 0;
    t.kind = TK_STR;
    t.str = buf;
    t.str_len = n;
  } else {
    for (int i = 0; puncts[i]; i++) {
      size_t n = strlen(puncts[i]);
      if (!strncmp(l->p, puncts[i], n)) {
        t.kind = TK_PUNCT;
        l->p += n;
        break;
      }
    }
    if (t.kind != TK_PUNCT) syntax_error("unexpected character '%c'", c);
  }
  t.len = (int)(l->p - t.start);
  return t;
}

/* ======================================================================
 * Compiler state
 * ==================================================================== */
typedef struct Local {
  const char *name;
  int name_len;
  int slot;
  int depth;
} Local;

typedef struct Loop {
  struct Loop *outer;
  int continue_target; /* -1: collect in `continues` and patch later */
  int *breaks, nbreaks, cap_breaks; /* heap-allocated: keeps parser frames small */
  int *continues, ncontinues, cap_continues;
} Loop;

static void add_patch(int **v, int *n, int *cap, int at) {
  if (*n == *cap) {
    *cap = *cap ? *cap * 2 : 8;
    *v = xrealloc(*v, *cap * sizeof(int));
  }
  (*v)[(*n)++] = at;
}
static void free_loop(Loop *l) {
  free(l->breaks);
  free(l->continues);
}

typedef struct FnState {
  struct FnState *outer;
  Function *fn;
  uint8_t *code;
  int len, cap;
  Value *consts;
  int nconsts, cap_consts;
  Local locals[1024];
  int nnames;    /* visible names */
  int nslots;    /* allocated local slots (never reused) */
  int scope_depth;
  bool toplevel;
  Loop *loop;
  /* For the DUP/SET/POP peephole. */
  int last_op, prev_op, barrier;
} FnState;

typedef struct Compiler {
  Lexer lx;
  Token cur, next;
  FnState *fs;
  int nesting; /* recursion depth of parse_prec/statement */
} Compiler;

/* Bound the parser's recursion so that deeply nested input is a syntax
 * error rather than a native stack overflow. */
#define MAX_NESTING 1000
static void enter(Compiler *c) {
  if (++c->nesting > MAX_NESTING) syntax_error("nesting too deep");
}
static void leave(Compiler *c) { c->nesting--; }

static void advance(Compiler *c) {
  c->cur = c->next;
  c->next = lex(&c->lx);
  cur_line = c->cur.line;
}
static bool tok_is(Token *t, const char *s) {
  return (t->kind == TK_PUNCT || t->kind == TK_IDENT) && (int)strlen(s) == t->len &&
         !strncmp(t->start, s, t->len);
}
static bool check(Compiler *c, const char *s) { return tok_is(&c->cur, s); }
static bool accept(Compiler *c, const char *s) {
  if (!check(c, s)) return false;
  advance(c);
  return true;
}
static void expect(Compiler *c, const char *s) {
  if (!accept(c, s)) syntax_error("expected '%s' but got '%.*s'", s, c->cur.len, c->cur.start);
}
static char *tok_name(Token *t) {
  char *s = xmalloc(t->len + 1);
  memcpy(s, t->start, t->len);
  s[t->len] = 0;
  return s;
}

static const char *keywords[] = {"var",   "let",  "const",  "function", "return", "if",
                                 "else",  "while", "for",   "break",    "continue", "true",
                                 "false", "null", "undefined", NULL};
static bool is_keyword(Token *t) {
  for (int i = 0; keywords[i]; i++)
    if (tok_is(t, keywords[i])) return true;
  return false;
}
static char *expect_ident(Compiler *c) {
  if (c->cur.kind != TK_IDENT || is_keyword(&c->cur))
    syntax_error("expected identifier but got '%.*s'", c->cur.len, c->cur.start);
  char *s = tok_name(&c->cur);
  advance(c);
  return s;
}

/* ---------------------------------------------------------------------- */
/* Emission                                                                */
/* ---------------------------------------------------------------------- */
static void emit_byte(Compiler *c, int b) {
  FnState *fs = c->fs;
  if (fs->len == fs->cap) {
    fs->cap = fs->cap ? fs->cap * 2 : 256;
    fs->code = xrealloc(fs->code, fs->cap);
  }
  fs->code[fs->len++] = (uint8_t)b;
  if (fs->len > MAX_CODE) syntax_error("function too large");
}
static int emit_op(Compiler *c, int op) {
  FnState *fs = c->fs;
  fs->prev_op = fs->last_op;
  fs->last_op = fs->len;
  emit_byte(c, op);
  return fs->last_op;
}
static void emit_op16(Compiler *c, int op, int arg) {
  emit_op(c, op);
  emit_byte(c, arg & 0xff);
  emit_byte(c, (arg >> 8) & 0xff);
}
static int add_const(Compiler *c, Value v) {
  FnState *fs = c->fs;
  for (int i = 0; i < fs->nconsts; i++)
    if (fs->consts[i] == v) return i;
  if (fs->nconsts == MAX_CONSTS) syntax_error("too many constants");
  if (fs->nconsts == fs->cap_consts) {
    fs->cap_consts = fs->cap_consts ? fs->cap_consts * 2 : 16;
    fs->consts = xrealloc(fs->consts, fs->cap_consts * sizeof(Value));
  }
  fs->consts[fs->nconsts] = v;
  return fs->nconsts++;
}
static void emit_const(Compiler *c, Value v) { emit_op16(c, OP_CONST, add_const(c, v)); }

/* A label is a position that jumps may target. Remember it so peepholes
 * don't rewrite code across it. */
static int label(Compiler *c) { return c->fs->barrier = c->fs->len; }
static int emit_jump(Compiler *c, int op) {
  emit_op16(c, op, 0xffff);
  return c->fs->len - 2;
}
static void patch_jump_to(Compiler *c, int at, int target) {
  c->fs->code[at] = target & 0xff;
  c->fs->code[at + 1] = (target >> 8) & 0xff;
}
static void patch_jump(Compiler *c, int at) { patch_jump_to(c, at, label(c)); }

/* "x = e;" compiles to "e DUP SET_LOCAL x POP"; turn it into "e SET_LOCAL x".
 * "x++;" compiles to "GET x TONUM DUP INC SET x POP"; turn it into
 * "GET x INC SET x". */
static void emit_pop(Compiler *c) {
  FnState *fs = c->fs;
  int l = fs->last_op;
  if (l >= 3 && fs->barrier <= l - 3 &&
      (fs->code[l] == OP_SET_LOCAL || fs->code[l] == OP_SET_GLOBAL) &&
      fs->code[l - 3] == OP_TONUM && fs->code[l - 2] == OP_DUP &&
      (fs->code[l - 1] == OP_INC || fs->code[l - 1] == OP_DEC)) {
    fs->code[l - 3] = fs->code[l - 1];
    memmove(fs->code + l - 2, fs->code + l, 3);
    fs->len -= 2;
    fs->last_op = l - 2;
    fs->prev_op = -1;
    return;
  }
  if (fs->last_op >= 0 && fs->prev_op >= 0 && fs->prev_op + 1 == fs->last_op &&
      fs->code[fs->prev_op] == OP_DUP && fs->barrier <= fs->prev_op &&
      (fs->code[fs->last_op] == OP_SET_LOCAL || fs->code[fs->last_op] == OP_SET_GLOBAL)) {
    memmove(fs->code + fs->prev_op, fs->code + fs->last_op, 3);
    fs->len--;
    fs->last_op = fs->prev_op;
    fs->prev_op = -1;
    return;
  }
  emit_op(c, OP_POP);
}

/* ---------------------------------------------------------------------- */
/* Scopes                                                                  */
/* ---------------------------------------------------------------------- */
static bool is_global_scope(Compiler *c) { return c->fs->toplevel && c->fs->scope_depth == 0; }

static int resolve_local(Compiler *c, Token *name) {
  FnState *fs = c->fs;
  for (int i = fs->nnames - 1; i >= 0; i--)
    if (fs->locals[i].name_len == name->len && !strncmp(fs->locals[i].name, name->start, name->len))
      return fs->locals[i].slot;
  return -1;
}
static int declare_local(Compiler *c, const char *name) {
  FnState *fs = c->fs;
  if (fs->nnames == 1024 || fs->nslots == MAX_LOCALS) syntax_error("too many locals");
  Local *l = &fs->locals[fs->nnames++];
  l->name = name;
  l->name_len = (int)strlen(name);
  l->depth = fs->scope_depth;
  l->slot = fs->nslots++;
  return l->slot;
}
static void begin_scope(Compiler *c) { c->fs->scope_depth++; }
static void end_scope(Compiler *c) {
  FnState *fs = c->fs;
  fs->scope_depth--;
  while (fs->nnames > 0 && fs->locals[fs->nnames - 1].depth > fs->scope_depth) fs->nnames--;
}

/* ======================================================================
 * Expressions
 * ==================================================================== */
enum {
  PREC_NONE,
  PREC_ASSIGN,
  PREC_TERNARY,
  PREC_OR,
  PREC_AND,
  PREC_BOR,
  PREC_BXOR,
  PREC_BAND,
  PREC_EQUALITY,
  PREC_COMPARE,
  PREC_SHIFT,
  PREC_ADD,
  PREC_MUL,
  PREC_UNARY,
};

static const struct {
  const char *tok;
  int prec, op;
} binops[] = {
    {"?", PREC_TERNARY, -1},    {"||", PREC_OR, -1},        {"&&", PREC_AND, -1},
    {"|", PREC_BOR, OP_BOR},    {"^", PREC_BXOR, OP_BXOR},  {"&", PREC_BAND, OP_BAND},
    {"==", PREC_EQUALITY, OP_EQ}, {"!=", PREC_EQUALITY, OP_NE}, {"===", PREC_EQUALITY, OP_SEQ},
    {"!==", PREC_EQUALITY, OP_SNE}, {"<", PREC_COMPARE, OP_LT}, {"<=", PREC_COMPARE, OP_LE},
    {">", PREC_COMPARE, OP_GT}, {">=", PREC_COMPARE, OP_GE}, {"<<", PREC_SHIFT, OP_SHL},
    {">>", PREC_SHIFT, OP_SHR}, {">>>", PREC_SHIFT, OP_USHR}, {"+", PREC_ADD, OP_ADD},
    {"-", PREC_ADD, OP_SUB},    {"*", PREC_MUL, OP_MUL},    {"/", PREC_MUL, OP_DIV},
    {"%", PREC_MUL, OP_MOD},    {NULL, 0, 0}};

static const struct {
  const char *tok;
  int op;
} assignops[] = {{"=", -1},        {"+=", OP_ADD},   {"-=", OP_SUB},  {"*=", OP_MUL},
                 {"/=", OP_DIV},   {"%=", OP_MOD},   {"&=", OP_BAND}, {"|=", OP_BOR},
                 {"^=", OP_BXOR},  {"<<=", OP_SHL},  {">>=", OP_SHR}, {">>>=", OP_USHR},
                 {NULL, 0}};

/* A not-yet-loaded assignable expression. For LV_ELEM, the array and the
 * index have already been pushed. */
enum { LV_NONE, LV_LOCAL, LV_GLOBAL, LV_ELEM };
typedef struct LV {
  int kind, idx;
} LV;

static void expression(Compiler *c);
static void parse_prec(Compiler *c, int prec);

static void load_lv(Compiler *c, LV lv) {
  switch (lv.kind) {
  case LV_LOCAL: emit_op16(c, OP_GET_LOCAL, lv.idx); break;
  case LV_GLOBAL: emit_op16(c, OP_GET_GLOBAL, lv.idx); break;
  case LV_ELEM: emit_op(c, OP_GET_ELEM); break;
  }
}
/* Store top of stack into lv, leaving the value on the stack. */
static void store_lv(Compiler *c, LV lv) {
  switch (lv.kind) {
  case LV_LOCAL: emit_op(c, OP_DUP); emit_op16(c, OP_SET_LOCAL, lv.idx); break;
  case LV_GLOBAL: emit_op(c, OP_DUP); emit_op16(c, OP_SET_GLOBAL, lv.idx); break;
  case LV_ELEM: emit_op(c, OP_SET_ELEM); break;
  default: syntax_error("invalid assignment target");
  }
}
static void dup_lv_operands(Compiler *c, LV lv) {
  if (lv.kind == LV_ELEM) emit_op(c, OP_DUP2);
}

static LV primary_postfix(Compiler *c) {
  LV lv = {LV_NONE, 0};
  Token t = c->cur;
  if (t.kind == TK_NUM) {
    advance(c);
    emit_const(c, mk_number(t.num));
  } else if (t.kind == TK_STR) {
    advance(c);
    emit_const(c, str_value(t.str, t.str_len));
  } else if (accept(c, "true")) {
    emit_const(c, V_TRUE);
  } else if (accept(c, "false")) {
    emit_const(c, V_FALSE);
  } else if (accept(c, "null")) {
    emit_const(c, V_NULL);
  } else if (accept(c, "undefined")) {
    emit_const(c, V_UNDEF);
  } else if (accept(c, "(")) {
    expression(c);
    expect(c, ")");
  } else if (accept(c, "[")) {
    int n = 0;
    while (!check(c, "]")) {
      parse_prec(c, PREC_ASSIGN);
      n++;
      if (!accept(c, ",")) break;
    }
    expect(c, "]");
    emit_op16(c, OP_NEW_ARRAY, n);
  } else if (t.kind == TK_IDENT && !is_keyword(&t)) {
    advance(c);
    int slot = resolve_local(c, &t);
    if (slot >= 0) {
      lv.kind = LV_LOCAL;
      lv.idx = slot;
    } else {
      lv.kind = LV_GLOBAL;
      lv.idx = global_index(tok_name(&t));
    }
  } else if (tok_is(&t, "function")) {
    syntax_error("function expressions / closures are not supported");
  } else {
    syntax_error("unexpected '%.*s'", t.len, t.start);
  }

  for (;;) {
    if (accept(c, "(")) {
      load_lv(c, lv);
      int argc = 0;
      while (!check(c, ")")) {
        parse_prec(c, PREC_ASSIGN);
        argc++;
        if (!accept(c, ",")) break;
      }
      expect(c, ")");
      if (argc > 255) syntax_error("too many arguments");
      emit_op(c, OP_CALL);
      emit_byte(c, argc);
      lv.kind = LV_NONE;
    } else if (accept(c, "[")) {
      load_lv(c, lv);
      expression(c);
      expect(c, "]");
      lv.kind = LV_ELEM;
    } else if (accept(c, ".")) {
      load_lv(c, lv);
      char *name = expect_ident(c);
      if (strcmp(name, "length")) syntax_error("only the .length property is supported");
      emit_op(c, OP_GET_LENGTH);
      lv.kind = LV_NONE;
    } else {
      return lv;
    }
  }
}

/* Emits ++/-- on lv. Leaves the new value (prefix) or old value (postfix). */
static void increment(Compiler *c, LV lv, bool inc, bool prefix) {
  if (lv.kind == LV_NONE) syntax_error("invalid increment operand");
  int op = inc ? OP_INC : OP_DEC;
  dup_lv_operands(c, lv);
  load_lv(c, lv);
  if (lv.kind == LV_ELEM) {
    /* a[i]++ is computed as (++a[i]) - 1, which avoids a stack rotate op. */
    emit_op(c, op);
    store_lv(c, lv);
    if (!prefix) emit_op(c, inc ? OP_DEC : OP_INC);
    return;
  }
  if (prefix) {
    emit_op(c, op);
  } else {
    emit_op(c, OP_TONUM);
    emit_op(c, OP_DUP);
    emit_op(c, op);
  }
  store_lv(c, lv);
  if (!prefix) emit_pop(c);
}

static LV unary(Compiler *c) {
  LV none = {LV_NONE, 0};
  if (accept(c, "!")) {
    parse_prec(c, PREC_UNARY);
    emit_op(c, OP_NOT);
    return none;
  }
  if (accept(c, "~")) {
    parse_prec(c, PREC_UNARY);
    emit_op(c, OP_BNOT);
    return none;
  }
  if (accept(c, "+")) {
    parse_prec(c, PREC_UNARY);
    emit_op(c, OP_TONUM);
    return none;
  }
  if (accept(c, "-")) {
    if (c->cur.kind == TK_NUM) { /* fold negative literals */
      double d = c->cur.num;
      advance(c);
      emit_const(c, mk_number(-d));
    } else {
      parse_prec(c, PREC_UNARY);
      emit_op(c, OP_NEG);
    }
    return none;
  }
  if (check(c, "++") || check(c, "--")) {
    bool inc = check(c, "++");
    advance(c);
    increment(c, primary_postfix(c), inc, true);
    return none;
  }
  LV lv = primary_postfix(c);
  if (check(c, "++") || check(c, "--")) {
    bool inc = check(c, "++");
    advance(c);
    increment(c, lv, inc, false);
    return none;
  }
  return lv;
}

static void parse_prec_inner(Compiler *c, int prec);
static void parse_prec(Compiler *c, int prec) {
  enter(c);
  parse_prec_inner(c, prec);
  leave(c);
}
static void parse_prec_inner(Compiler *c, int prec) {
  LV lv = unary(c);
  if (lv.kind != LV_NONE) {
    int aop = -2;
    for (int i = 0; assignops[i].tok; i++)
      if (check(c, assignops[i].tok)) aop = assignops[i].op;
    if (aop != -2 && prec <= PREC_ASSIGN) {
      advance(c);
      if (aop == -1) {
        parse_prec(c, PREC_ASSIGN);
      } else {
        dup_lv_operands(c, lv);
        load_lv(c, lv);
        parse_prec(c, PREC_ASSIGN);
        emit_op(c, aop);
      }
      store_lv(c, lv);
      return;
    }
    load_lv(c, lv);
  }

  for (;;) {
    int i;
    for (i = 0; binops[i].tok; i++)
      if (check(c, binops[i].tok)) break;
    if (!binops[i].tok || binops[i].prec < prec) return;
    int bprec = binops[i].prec;
    advance(c);
    if (bprec == PREC_TERNARY) {
      int else_jump = emit_jump(c, OP_JMP_IF_FALSE);
      parse_prec(c, PREC_ASSIGN);
      expect(c, ":");
      int end_jump = emit_jump(c, OP_JMP);
      patch_jump(c, else_jump);
      parse_prec(c, PREC_ASSIGN);
      patch_jump(c, end_jump);
    } else if (bprec == PREC_OR || bprec == PREC_AND) {
      emit_op(c, OP_DUP);
      int j = emit_jump(c, bprec == PREC_OR ? OP_JMP_IF_TRUE : OP_JMP_IF_FALSE);
      emit_op(c, OP_POP);
      parse_prec(c, bprec + 1);
      patch_jump(c, j);
    } else {
      parse_prec(c, bprec + 1);
      emit_op(c, binops[i].op);
    }
  }
}

static void expression(Compiler *c) { parse_prec(c, PREC_ASSIGN); }

/* ======================================================================
 * Statements
 * ==================================================================== */
static void statement(Compiler *c);
static Function *finish_function(Compiler *c);

static void block(Compiler *c) {
  begin_scope(c);
  while (!check(c, "}") && c->cur.kind != TK_EOF) statement(c);
  expect(c, "}");
  end_scope(c);
}

static void var_declaration(Compiler *c, bool is_var) {
  do {
    char *name = expect_ident(c);
    bool has_init = accept(c, "=");
    if (has_init) parse_prec(c, PREC_ASSIGN);
    if (is_global_scope(c)) {
      int g = global_index(name);
      if (has_init || !is_var) {
        if (!has_init) emit_const(c, V_UNDEF);
        emit_op16(c, OP_SET_GLOBAL, g);
      }
    } else {
      if (!has_init) emit_const(c, V_UNDEF);
      emit_op16(c, OP_SET_LOCAL, declare_local(c, name));
    }
  } while (accept(c, ","));
}

static void function_declaration(Compiler *c) {
  if (!is_global_scope(c)) syntax_error("functions may only be declared at the top level");
  char *name = expect_ident(c);
  int g = global_index(name);
  FnState fs = {0};
  fs.outer = c->fs;
  fs.fn = xmalloc(sizeof(Function));
  memset(fs.fn, 0, sizeof(Function));
  fs.fn->name = name;
  fs.last_op = fs.prev_op = -1;
  c->fs = &fs;
  expect(c, "(");
  while (!check(c, ")")) {
    declare_local(c, expect_ident(c));
    fs.fn->nparams++;
    if (!accept(c, ",")) break;
  }
  expect(c, ")");
  expect(c, "{");
  begin_scope(c);
  while (!check(c, "}") && c->cur.kind != TK_EOF) statement(c);
  expect(c, "}");
  Function *fn = finish_function(c);
  c->fs = fs.outer;
  /* Function declarations are hoisted: bind the global at compile time. */
  vm_globals[g] = mk_obj(fn);
}

static void loop_body(Compiler *c, Loop *loop) {
  loop->outer = c->fs->loop;
  c->fs->loop = loop;
  statement(c);
  c->fs->loop = loop->outer;
}

static void statement_inner(Compiler *c);
static void statement(Compiler *c) {
  enter(c);
  statement_inner(c);
  leave(c);
}
static void statement_inner(Compiler *c) {
  if (accept(c, "{")) {
    block(c);
  } else if (accept(c, ";")) {
  } else if (accept(c, "var")) {
    var_declaration(c, true);
    accept(c, ";");
  } else if (accept(c, "let") || accept(c, "const")) {
    var_declaration(c, false);
    accept(c, ";");
  } else if (accept(c, "function")) {
    function_declaration(c);
  } else if (accept(c, "return")) {
    if (check(c, ";") || check(c, "}"))
      emit_const(c, V_UNDEF);
    else
      expression(c);
    emit_op(c, OP_RETURN);
    accept(c, ";");
  } else if (accept(c, "if")) {
    expect(c, "(");
    expression(c);
    expect(c, ")");
    int else_jump = emit_jump(c, OP_JMP_IF_FALSE);
    statement(c);
    if (accept(c, "else")) {
      int end_jump = emit_jump(c, OP_JMP);
      patch_jump(c, else_jump);
      statement(c);
      patch_jump(c, end_jump);
    } else {
      patch_jump(c, else_jump);
    }
  } else if (accept(c, "while")) {
    Loop loop = {0};
    int start = label(c);
    loop.continue_target = start;
    expect(c, "(");
    expression(c);
    expect(c, ")");
    int exit_jump = emit_jump(c, OP_JMP_IF_FALSE);
    loop_body(c, &loop);
    emit_op16(c, OP_JMP, start);
    patch_jump(c, exit_jump);
    for (int i = 0; i < loop.nbreaks; i++) patch_jump(c, loop.breaks[i]);
    free_loop(&loop);
  } else if (accept(c, "for")) {
    /*   init
     * cond:  <cond> JMP_IF_FALSE exit      (no cond: nothing)
     *        <body>
     * cont:  <update>
     *        JMP cond
     * exit:                                                       */
    begin_scope(c);
    expect(c, "(");
    if (accept(c, "var")) var_declaration(c, true);
    else if (accept(c, "let") || accept(c, "const")) var_declaration(c, false);
    else if (!check(c, ";")) { expression(c); emit_pop(c); }
    expect(c, ";");
    int cond = label(c);
    int exit_jump = -1;
    if (!check(c, ";")) {
      expression(c);
      exit_jump = emit_jump(c, OP_JMP_IF_FALSE);
    }
    expect(c, ";");
    /* The update clause is compiled after the body, so remember its tokens
     * and re-lex them later. */
    Lexer saved_lx = c->lx;
    Token saved_cur = c->cur, saved_next = c->next;
    int nesting = 0;
    while (!(nesting == 0 && check(c, ")"))) {
      if (c->cur.kind == TK_EOF) syntax_error("unterminated for");
      if (check(c, "(")) nesting++;
      if (check(c, ")")) nesting--;
      advance(c);
    }
    expect(c, ")");
    Loop loop = {0};
    loop.continue_target = -1;
    loop_body(c, &loop);
    for (int i = 0; i < loop.ncontinues; i++) patch_jump(c, loop.continues[i]);
    label(c);
    Lexer after_lx = c->lx;
    Token after_cur = c->cur, after_next = c->next;
    c->lx = saved_lx;
    c->cur = saved_cur;
    c->next = saved_next;
    if (!check(c, ")")) {
      expression(c);
      emit_pop(c);
    }
    c->lx = after_lx;
    c->cur = after_cur;
    c->next = after_next;
    emit_op16(c, OP_JMP, cond);
    if (exit_jump >= 0) patch_jump(c, exit_jump);
    for (int i = 0; i < loop.nbreaks; i++) patch_jump(c, loop.breaks[i]);
    free_loop(&loop);
    end_scope(c);
  } else if (accept(c, "break")) {
    Loop *l = c->fs->loop;
    if (!l) syntax_error("break outside loop");
    add_patch(&l->breaks, &l->nbreaks, &l->cap_breaks, emit_jump(c, OP_JMP));
    accept(c, ";");
  } else if (accept(c, "continue")) {
    Loop *l = c->fs->loop;
    if (!l) syntax_error("continue outside loop");
    if (l->continue_target >= 0) {
      emit_op16(c, OP_JMP, l->continue_target);
    } else {
      add_patch(&l->continues, &l->ncontinues, &l->cap_continues, emit_jump(c, OP_JMP));
    }
    accept(c, ";");
  } else {
    expression(c);
    emit_pop(c);
    accept(c, ";");
  }
}

/* ======================================================================
 * Bytecode verifier. Computes the operand stack depth at every instruction
 * and marks jump targets (the JIT needs both: stack slots become fixed frame
 * offsets, jump targets are basic block boundaries / OSR entry points), and
 * CHECKS every invariant the interpreter, the JIT and the disassembler rely
 * on, so that their safety doesn't depend on the compiler being correct:
 *
 *   - 1 <= code_len <= MAX_CODE, nparams <= nlocals <= MAX_LOCALS
 *   - linear decoding from pc 0 covers the code exactly; every opcode is
 *     valid and every operand in range: CONST k < nconsts, locals
 *     < nlocals, globals < vm_nglobals, jump targets are instruction starts
 *   - along every path from pc 0 the stack depth is the same at each
 *     instruction, never underflows (each op pops at most the depth) and
 *     stays <= MAX_DEPTH; control never falls off the end of the code
 *
 * depth[pc] >= 0 exactly for the reachable instruction starts; max_stack
 * bounds depth + pushes everywhere.
 * ==================================================================== */
static int insn_pops(Function *fn, int pc) {
  int op = fn->code[pc];
  switch (op) {
  case OP_CONST: case OP_GET_LOCAL: case OP_GET_GLOBAL: case OP_JMP: return 0;
  case OP_POP: case OP_DUP: case OP_SET_LOCAL: case OP_SET_GLOBAL: case OP_JMP_IF_FALSE:
  case OP_JMP_IF_TRUE: case OP_RETURN: case OP_GET_LENGTH: return 1;
  case OP_DUP2: case OP_GET_ELEM: return 2;
  case OP_SET_ELEM: return 3;
  case OP_CALL: return fn->code[pc + 1] + 1;
  case OP_NEW_ARRAY: return read_u16(fn->code + pc + 1);
  default: return is_binop(op) ? 2 : 1; /* unary ops */
  }
}
static int insn_pushes(Function *fn, int pc) {
  switch (fn->code[pc]) {
  case OP_POP: case OP_SET_LOCAL: case OP_SET_GLOBAL: case OP_JMP: case OP_JMP_IF_FALSE:
  case OP_JMP_IF_TRUE: case OP_RETURN: return 0;
  case OP_DUP: return 2;
  case OP_DUP2: return 4;
  default: return 1;
  }
}

__attribute__((noreturn)) static void invalid_bytecode(Function *fn, int pc, const char *why) {
  fprintf(stderr, "internal error: invalid bytecode in %s at pc %d: %s\n", fn->name, pc, why);
  exit(1);
}

static void analyze(Function *fn) {
  int n = fn->code_len;
  if (n < 1 || n > MAX_CODE) invalid_bytecode(fn, 0, "bad code length");
  if (fn->nlocals < 0 || fn->nlocals > MAX_LOCALS || fn->nparams < 0 || fn->nparams > fn->nlocals)
    invalid_bytecode(fn, 0, "bad number of locals");
  fn->depth = xmalloc(n * sizeof(int16_t));
  fn->is_target = xmalloc(n);
  fn->feedback = xmalloc(n);
  uint8_t *is_insn = xmalloc(n);
  memset(fn->is_target, 0, n);
  memset(fn->feedback, 0, n);
  memset(is_insn, 0, n);
  for (int i = 0; i < n; i++) fn->depth[i] = -1;

  /* Pass 1: linear decoding and operand checks. */
  for (int pc = 0; pc < n;) {
    int op = fn->code[pc];
    if (op >= OP__COUNT) invalid_bytecode(fn, pc, "bad opcode");
    if (pc + op_size(op) > n) invalid_bytecode(fn, pc, "truncated instruction");
    is_insn[pc] = 1;
    int arg = op_operand_bytes[op] == 2 ? read_u16(fn->code + pc + 1) : 0;
    switch (op) {
    case OP_CONST: if (arg >= fn->nconsts) invalid_bytecode(fn, pc, "bad constant"); break;
    case OP_GET_LOCAL: case OP_SET_LOCAL:
      if (arg >= fn->nlocals) invalid_bytecode(fn, pc, "bad local");
      break;
    case OP_GET_GLOBAL: case OP_SET_GLOBAL:
      if (arg >= vm_nglobals) invalid_bytecode(fn, pc, "bad global");
      break;
    }
    pc += op_size(op);
  }
  for (int pc = 0; pc < n; pc += op_size(fn->code[pc])) {
    int op = fn->code[pc];
    if (op == OP_JMP || op == OP_JMP_IF_FALSE || op == OP_JMP_IF_TRUE) {
      int t = read_u16(fn->code + pc + 1);
      if (t >= n || !is_insn[t]) invalid_bytecode(fn, pc, "bad jump target");
    }
  }

  /* Pass 2: stack depths along all paths from pc 0. */
  int *work = xmalloc(n * sizeof(int)), nwork = 0;
  fn->depth[0] = 0;
  work[nwork++] = 0;
  int max = 0;
  while (nwork) {
    int pc = work[--nwork];
    int op = fn->code[pc], d0 = fn->depth[pc];
    int pops = insn_pops(fn, pc), pushes = insn_pushes(fn, pc);
    if (pops > d0) invalid_bytecode(fn, pc, "stack underflow");
    if (d0 + pushes > max) max = d0 + pushes;
    if (max > MAX_DEPTH) invalid_bytecode(fn, pc, "stack too deep");
    int d = d0 - pops + pushes;
    int succ[2], nsucc = 0;
    if (op == OP_JMP || op == OP_JMP_IF_FALSE || op == OP_JMP_IF_TRUE) {
      int t = read_u16(fn->code + pc + 1);
      fn->is_target[t] = 1;
      succ[nsucc++] = t;
    }
    if (op != OP_JMP && op != OP_RETURN) {
      int next = pc + op_size(op);
      if (next >= n) invalid_bytecode(fn, pc, "falls off the end");
      succ[nsucc++] = next;
    }
    for (int i = 0; i < nsucc; i++) {
      int t = succ[i];
      if (fn->depth[t] < 0) {
        fn->depth[t] = (int16_t)d;
        work[nwork++] = t; /* each pc is pushed at most once: nwork <= n */
      } else if (fn->depth[t] != d) {
        invalid_bytecode(fn, t, "inconsistent stack depth");
      }
    }
  }
  free(work);
  free(is_insn);
  fn->max_stack = max + 1;
}

static Function *finish_function(Compiler *c) {
  FnState *fs = c->fs;
  emit_const(c, V_UNDEF);
  emit_op(c, OP_RETURN);
  Function *fn = fs->fn;
  fn->h.type = OBJ_FUNCTION;
  fn->code = fs->code;
  fn->code_len = fs->len;
  fn->consts = fs->consts;
  fn->nconsts = fs->nconsts;
  fn->nlocals = fs->nslots;
  analyze(fn);
  if (opt.dump_bytecode) disasm_function(stderr, fn);
  return fn;
}

Function *compile_program(const char *src, const char *filename) {
  Compiler c = {0};
  cur_filename = filename;
  c.lx.src = c.lx.p = src;
  c.lx.filename = filename;
  c.lx.line = 1;
  FnState fs = {0};
  fs.fn = xmalloc(sizeof(Function));
  memset(fs.fn, 0, sizeof(Function));
  fs.fn->name = "<main>";
  fs.toplevel = true;
  fs.last_op = fs.prev_op = -1;
  c.fs = &fs;
  c.next = lex(&c.lx);
  advance(&c);
  while (c.cur.kind != TK_EOF) statement(&c);
  return finish_function(&c);
}

/* ======================================================================
 * Bytecode disassembler
 * ==================================================================== */
int disasm_insn(FILE *out, Function *fn, int pc) {
  int op = fn->code[pc];
  fprintf(out, "%5d  %-13s", pc, op_names[op]);
  const uint8_t *a = fn->code + pc + 1;
  switch (op) {
  case OP_CONST: {
    int k = read_u16(a);
    fprintf(out, "#%-5d ; ", k);
    print_value(out, fn->consts[k]);
    break;
  }
  case OP_GET_GLOBAL: case OP_SET_GLOBAL:
    fprintf(out, "%-6d ; %s", read_u16(a), vm_global_names[read_u16(a)]);
    break;
  case OP_CALL: fprintf(out, "%d", a[0]); break;
  default:
    if (op_operand_bytes[op] == 2) fprintf(out, "%d", read_u16(a));
  }
  return pc + op_size(op);
}

void disasm_function(FILE *out, Function *fn) {
  fprintf(out, "== bytecode for %s (params=%d locals=%d stack=%d) ==\n", fn->name, fn->nparams,
          fn->nlocals, fn->max_stack);
  for (int pc = 0; pc < fn->code_len;) {
    fprintf(out, "%c", fn->is_target[pc] ? '>' : ' ');
    pc = disasm_insn(out, fn, pc);
    fputc('\n', out);
  }
}
