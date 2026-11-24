/* The RISC-V (RV64IMD) JIT compiler.
 *
 * Design in one paragraph: JIT code uses the *same frame layout* as the
 * interpreter. Every bytecode instruction is translated to a short sequence
 * of machine code that loads its operands from the frame (s1 = &slots[0]),
 * computes, and stores the result back. Because the operand stack depth at
 * each pc is statically known, every stack slot is just a fixed offset from
 * s1. The memory frame is therefore always exactly what the interpreter
 * would have, so
 *   - OSR (entering JIT code in the middle of a loop) = jump to the native
 *     address of a loop-header pc, and
 *   - deoptimization (bailing out when a speculation fails) = record the
 *     bytecode pc and stack depth and return to the interpreter.
 *
 * Type speculation: the interpreter recorded which types each operation saw.
 * If e.g. an ADD only ever saw int32s, we emit an inline int32 add guarded
 * by tag checks and an overflow check; if it saw ints and doubles we emit an
 * inline FPU add; otherwise we call the generic C runtime. A failed guard
 * jumps to a "deopt stub" that hands the frame back to the interpreter.
 *
 * Guard elimination: within a basic block we track what we already know
 * about each stack slot and local ("abstract types"), so e.g. after
 * checking that local `i` is an int once, later uses of `i` in the same
 * block skip the check, and the result of an int add is known to be int.
 *
 * Register conventions inside JIT code (all callee-saved, so they survive
 * calls into C helpers):
 *   s1 = frame slots    s2 = INT_BOX (0xFFF9<<48)   s3 = V_FALSE (0xFFFA<<48)
 *   s4 = 0xFFF9 (int tag)  s5 = Frame*   s6 = helper table   s7 = globals
 * a0-a7, t0-t6, ft0/ft1 are scratch.
 */
#include "js.h"

#include <limits.h>
#include <stdlib.h>
#include <sys/mman.h>
#if defined(__riscv)
#include <sys/cachectl.h>
#endif

bool jit_supported(void) {
#if defined(__riscv) && __riscv_xlen == 64
  return true;
#else
  return false;
#endif
}

/* ======================================================================
 * Instruction encoding
 * ==================================================================== */
enum {
  ZERO = 0, RA = 1, SP = 2, T0 = 5, T1 = 6, T2 = 7, S1 = 9, A0 = 10, A1, A2, A3, A4, A5, A6, A7,
  S0 = 8, S2 = 18, S3, S4, S5, S6, S7, S8, S9, S10, S11, T3 = 28, T4, T5, T6,
};
enum { FT0 = 0, FT1 = 1 };
enum { BEQ = 0, BNE = 1, BLT = 4, BGE = 5, BLTU = 6, BGEU = 7 };

#define R_SLOTS S1
#define R_INTBOX S2
#define R_FALSE S3
#define R_INTTAG S4
#define R_FRAME S5
#define R_HELPERS S6
#define R_GLOBALS S7

/* Every code generator below is its own function, opaque to the compiler's
 * interprocedural optimizations: the proofs verify the binary of each one
 * against the Lean model separately, so changing one must not perturb the
 * code (or register allocation) of the others. */
#define GEN __attribute__((noipa))

static uint32_t enc_r(int f7, int rs2, int rs1, int f3, int rd, int opc) {
  return (uint32_t)f7 << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 | rd << 7 | opc;
}
static uint32_t enc_i(int imm, int rs1, int f3, int rd, int opc) {
  return (uint32_t)(imm & 0xfff) << 20 | rs1 << 15 | f3 << 12 | rd << 7 | opc;
}
static uint32_t enc_s(int imm, int rs2, int rs1, int f3, int opc) {
  return (uint32_t)((imm >> 5) & 0x7f) << 25 | rs2 << 20 | rs1 << 15 | f3 << 12 |
         (imm & 0x1f) << 7 | opc;
}
static uint32_t enc_b(int imm, int rs2, int rs1, int f3) {
  return (uint32_t)((imm >> 12) & 1) << 31 | ((imm >> 5) & 0x3f) << 25 | rs2 << 20 | rs1 << 15 |
         f3 << 12 | ((imm >> 1) & 0xf) << 8 | ((imm >> 11) & 1) << 7 | 0x63;
}
static uint32_t enc_j(int imm, int rd) {
  return (uint32_t)((imm >> 20) & 1) << 31 | ((imm >> 1) & 0x3ff) << 21 | ((imm >> 11) & 1) << 20 |
         ((imm >> 12) & 0xff) << 12 | rd << 7 | 0x6f;
}

/* ======================================================================
 * JIT state
 * ==================================================================== */
struct JitCode {
  void *mem;
  size_t size;
  int *pc_map; /* bytecode pc -> byte offset of its machine code, or -1 */
  int code_len;
};

/* What we statically know about a value in a slot. */
enum { AT_UNKNOWN, AT_INT, AT_DOUBLE, AT_BOOL, AT_ARRAY };

typedef struct J {
  Function *fn;
  uint32_t *buf;
  int len, cap;
  int *pc_map; /* bytecode pc -> instruction index */
  struct { int at, target_pc; } *fix;
  int nfix, cap_fix;
  int deopt_exit, epilogue; /* instruction indices */
  int guards[64], nguards;  /* guard branches of the current op */
  int nguards_total;
  /* abstract state */
  uint8_t *stype; /* per operand stack slot */
  int *ssrc;      /* local the stack slot was loaded from (or -1) */
  uint8_t *ltype; /* per local */
  bool failed;
  /* virtual operand stack (see load_stack) */
  bool virt;       /* the current op keeps its result pending */
  int pb;          /* stack slots [pb, depth) are pending */
  uint8_t *pkind;  /* per stack slot */
  int64_t *parg;   /* the local (P_LOCAL) or the value (P_CONST) */
  int spb;         /* pending state at the start of the op, for its deopt stub */
  uint8_t spk[8];
  int64_t spa[8];
  /* loop facts (see check_facts) */
  const uint64_t *lf; /* per pc: assumed types of the first NFACT locals */
  uint64_t *nf;       /* per pc: what all jumps to the pc know (output) */
  int *head;          /* per pc: instruction index after the fact checks */
  bool falls;         /* the previous op may fall through */
} J;

static GEN void put(J *j, uint32_t insn) {
  if (j->len == j->cap) {
    j->cap = j->cap ? j->cap * 2 : 1024;
    j->buf = xrealloc(j->buf, j->cap * sizeof(uint32_t));
  }
  j->buf[j->len++] = insn;
}

/* --- RV64I --------------------------------------------------------------*/
static void ADD(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 0, rd, 0x33)); }
static void SUB(J *j, int rd, int a, int b) { put(j, enc_r(0x20, b, a, 0, rd, 0x33)); }
static void SLT(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 2, rd, 0x33)); }
static void SLTU(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 3, rd, 0x33)); }
static void XOR(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 4, rd, 0x33)); }
static void OR(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 6, rd, 0x33)); }
static void AND(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 7, rd, 0x33)); }
static void MUL(J *j, int rd, int a, int b) { put(j, enc_r(1, b, a, 0, rd, 0x33)); }
static void DIV(J *j, int rd, int a, int b) { put(j, enc_r(1, b, a, 4, rd, 0x33)); }
static void REM(J *j, int rd, int a, int b) { put(j, enc_r(1, b, a, 6, rd, 0x33)); }
static void ADDW(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 0, rd, 0x3b)); }
static void SUBW(J *j, int rd, int a, int b) { put(j, enc_r(0x20, b, a, 0, rd, 0x3b)); }
static void SLLW(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 1, rd, 0x3b)); }
static void SRLW(J *j, int rd, int a, int b) { put(j, enc_r(0, b, a, 5, rd, 0x3b)); }
static void SRAW(J *j, int rd, int a, int b) { put(j, enc_r(0x20, b, a, 5, rd, 0x3b)); }
static void ADDI(J *j, int rd, int a, int imm) { put(j, enc_i(imm, a, 0, rd, 0x13)); }
static void SLTIU(J *j, int rd, int a, int imm) { put(j, enc_i(imm, a, 3, rd, 0x13)); }
static void XORI(J *j, int rd, int a, int imm) { put(j, enc_i(imm, a, 4, rd, 0x13)); }
static void ANDI(J *j, int rd, int a, int imm) { put(j, enc_i(imm, a, 7, rd, 0x13)); }
static void SLLI(J *j, int rd, int a, int sh) { put(j, enc_i(sh, a, 1, rd, 0x13)); }
static void SRLI(J *j, int rd, int a, int sh) { put(j, enc_i(sh, a, 5, rd, 0x13)); }
static void ADDIW(J *j, int rd, int a, int imm) { put(j, enc_i(imm, a, 0, rd, 0x1b)); }
static void LD(J *j, int rd, int base, int off) { put(j, enc_i(off, base, 3, rd, 0x03)); }
static void LWU(J *j, int rd, int base, int off) { put(j, enc_i(off, base, 6, rd, 0x03)); }
static void SD(J *j, int rs, int base, int off) { put(j, enc_s(off, rs, base, 3, 0x23)); }
static void SW(J *j, int rs, int base, int off) { put(j, enc_s(off, rs, base, 2, 0x23)); }
static void LUI(J *j, int rd, int imm20) { put(j, (uint32_t)(imm20 & 0xfffff) << 12 | rd << 7 | 0x37); }
static void JALR(J *j, int rd, int rs, int off) { put(j, enc_i(off, rs, 0, rd, 0x67)); }
static void SEXT_W(J *j, int rd, int rs) { ADDIW(j, rd, rs, 0); }

/* --- RV64D ------------------------------------------------------------- */
static void FADD_D(J *j, int rd, int a, int b) { put(j, enc_r(0x01, b, a, 7, rd, 0x53)); }
static void FSUB_D(J *j, int rd, int a, int b) { put(j, enc_r(0x05, b, a, 7, rd, 0x53)); }
static void FMUL_D(J *j, int rd, int a, int b) { put(j, enc_r(0x09, b, a, 7, rd, 0x53)); }
static void FDIV_D(J *j, int rd, int a, int b) { put(j, enc_r(0x0d, b, a, 7, rd, 0x53)); }
static void FNEG_D(J *j, int rd, int a) { put(j, enc_r(0x11, a, a, 1, rd, 0x53)); }
static void FLE_D(J *j, int rd, int a, int b) { put(j, enc_r(0x51, b, a, 0, rd, 0x53)); }
static void FLT_D(J *j, int rd, int a, int b) { put(j, enc_r(0x51, b, a, 1, rd, 0x53)); }
static void FEQ_D(J *j, int rd, int a, int b) { put(j, enc_r(0x51, b, a, 2, rd, 0x53)); }
static void FCVT_D_W(J *j, int rd, int rs) { put(j, enc_r(0x69, 0, rs, 0, rd, 0x53)); }
static void FMV_X_D(J *j, int rd, int rs) { put(j, enc_r(0x71, 0, rs, 0, rd, 0x53)); }
static void FMV_D_X(J *j, int rd, int rs) { put(j, enc_r(0x79, 0, rs, 0, rd, 0x53)); }

/* Load an arbitrary 64-bit constant (lui/addiw for 32-bit values, otherwise
 * recursively build the upper part, shift, and add the low 12 bits). */
static void LI(J *j, int rd, int64_t v) {
  if (v >= -2048 && v < 2048) {
    ADDI(j, rd, ZERO, (int)v);
    return;
  }
  int64_t lo = ((v & 0xfff) ^ 0x800) - 0x800;
  if (v == (int32_t)v) {
    LUI(j, rd, (int)(((v - lo) >> 12) & 0xfffff));
    if (lo) ADDIW(j, rd, rd, (int)lo);
    return;
  }
  int64_t hi = (v - lo) >> 12;
  int shift = 12;
  while (!(hi & 1)) {
    hi >>= 1;
    shift++;
  }
  LI(j, rd, hi);
  SLLI(j, rd, rd, shift);
  if (lo) ADDI(j, rd, rd, (int)lo);
}

/* Loads/stores with offsets that may not fit in 12 bits. */
static GEN void LDX(J *j, int rd, int base, int off) {
  if (off >= -2048 && off < 2048) {
    LD(j, rd, base, off);
  } else {
    LI(j, T6, off);
    ADD(j, T6, T6, base);
    LD(j, rd, T6, 0);
  }
}
static GEN void SDX(J *j, int rs, int base, int off) {
  if (off >= -2048 && off < 2048) {
    SD(j, rs, base, off);
  } else {
    LI(j, T6, off);
    ADD(j, T6, T6, base);
    SD(j, rs, T6, 0);
  }
}

/* --- Branches and jumps ------------------------------------------------ */
/* Emit a forward branch whose target is patched later with patch_here(). */
static int branch_fwd(J *j, int f3, int rs1, int rs2) {
  put(j, enc_b(0, rs2, rs1, f3));
  return j->len - 1;
}
static int jump_fwd(J *j) {
  put(j, enc_j(0, ZERO));
  return j->len - 1;
}
static void patch_to(J *j, int at, int target) {
  int off = (target - at) * 4;
  uint32_t insn = j->buf[at];
  if ((insn & 0x7f) == 0x63) {
    if (off < -4096 || off >= 4096) j->failed = true;
    j->buf[at] = (insn & 0x01fff07f) | (enc_b(off, 0, 0, 0) & ~0x7fu);
  } else {
    if (off < -(1 << 20) || off >= (1 << 20)) j->failed = true;
    j->buf[at] = (insn & 0xfff) | (enc_j(off, 0) & ~0xfffu);
  }
}
static void patch_here(J *j, int at) { patch_to(j, at, j->len); }
static void jump_back(J *j, int target) {
  put(j, enc_j(0, ZERO));
  patch_to(j, j->len - 1, target);
}

/* Loop facts. A merge point normally forgets all types. Instead, its code
 * may start by checking assumed types lf[pc] of the first NFACT locals (4
 * bits each), deoptimizing if they don't hold; the code after the checks
 * (head[pc]) knows them. Entries from the interpreter, fallthrough and
 * forward jumps run the checks; a backward jump goes straight to the head
 * if the jump's state implies the facts. lf is only a hint: any lf is sound.
 * jit_compile takes it from the nf of a first pass. */
#define NFACT 16
static int fact(uint64_t f, int l) { return (int)(f >> (4 * l) & 15); }
static int nfact(J *j) { return j->fn->nlocals < NFACT ? j->fn->nlocals : NFACT; }
/* the current state implies facts f */
static bool implies(J *j, uint64_t f) {
  for (int l = 0; l < nfact(j); l++)
    if (fact(f, l) != AT_UNKNOWN && fact(f, l) != j->ltype[l]) return false;
  return true;
}
/* Record that a jump with the current state reaches pc: nf[pc] keeps the
 * facts it agrees on (nibble 15: no jump seen yet). */
static void note_jump(J *j, int pc) {
  uint64_t f = j->nf[pc], g = 0;
  for (int l = 0; l < nfact(j); l++) {
    int a = fact(f, l), t = j->ltype[l];
    if (a == 15 || a == t) g |= (uint64_t)t << (4 * l);
  }
  j->nf[pc] = g;
}

/* Jump to the code of bytecode `target_pc` (patched at the end, or now to
 * the head of a loop whose facts we know). */
static GEN void jump_to_pc(J *j, int target_pc) {
  note_jump(j, target_pc);
  if (j->head[target_pc] >= 0 && implies(j, j->lf[target_pc])) {
    jump_back(j, j->head[target_pc]);
    return;
  }
  if (j->nfix == j->cap_fix) {
    j->cap_fix = j->cap_fix ? j->cap_fix * 2 : 64;
    j->fix = xrealloc(j->fix, j->cap_fix * sizeof *j->fix);
  }
  j->fix[j->nfix].at = j->len;
  j->fix[j->nfix++].target_pc = target_pc;
  put(j, enc_j(0, ZERO));
}
/* "if !(rs1 <cond> rs2) goto target_pc": a short branch over a long jump,
 * since conditional branches only reach +-4KiB. */
static GEN void jump_to_pc_unless(J *j, int f3, int rs1, int rs2, int target_pc) {
  put(j, enc_b(8, rs2, rs1, f3));
  jump_to_pc(j, target_pc);
}

/* A speculation guard: if (rs1 <cond> rs2) deoptimize. All guards of an
 * instruction branch to a shared stub emitted after the instruction. */
static GEN void deopt_if(J *j, int f3, int rs1, int rs2) {
  if (j->nguards == 64) {
    j->failed = true;
    return;
  }
  j->guards[j->nguards++] = branch_fwd(j, f3, rs1, rs2);
  j->nguards_total++;
}

/* --- Calls into C ------------------------------------------------------ */
enum {
  H_BINOP, H_UNOP, H_TRUTHY, H_GET_ELEM, H_SET_ELEM, H_GET_LENGTH, H_NEW_ARRAY, H_CALL,
  H_NEW_OBJECT, H_GET_PROP, H_SET_PROP
};
static void *const helpers[] = {
    [H_BINOP] = (void *)rt_binop,           [H_UNOP] = (void *)rt_unop,
    [H_TRUTHY] = (void *)rt_truthy,         [H_GET_ELEM] = (void *)rt_get_elem,
    [H_SET_ELEM] = (void *)rt_set_elem,     [H_GET_LENGTH] = (void *)rt_get_length,
    [H_NEW_ARRAY] = (void *)rt_new_array,   [H_CALL] = (void *)rt_call,
    [H_NEW_OBJECT] = (void *)rt_new_object, [H_GET_PROP] = (void *)rt_get_prop,
    [H_SET_PROP] = (void *)rt_set_prop,
};
/* The first NLREG locals live in the callee-saved registers loc_regs. Their
 * frame slots are stale except right after spill_locals, which runs before
 * every helper call (helpers may collect garbage or inspect the frame) and at
 * the deopt exit. */
#define NLREG 5
static const int loc_regs[NLREG] = {S0, S8, S9, S10, S11};
static int nlreg(J *j) { return j->fn->nlocals < NLREG ? j->fn->nlocals : NLREG; }
static GEN void spill_locals(J *j) {
  for (int l = 0; l < nlreg(j); l++) SD(j, loc_regs[l], R_SLOTS, l * 8);
}
static GEN void fill_locals(J *j) {
  for (int l = 0; l < nlreg(j); l++) LD(j, loc_regs[l], R_SLOTS, l * 8);
}
static GEN void call_helper(J *j, int h) {
  spill_locals(j);
  LD(j, T0, R_HELPERS, h * 8);
  JALR(j, RA, T0, 0);
}

/* ======================================================================
 * Frame access, boxing, guards
 * ==================================================================== */
static int local_off(int i) { return i * 8; }
static int stack_off(J *j, int k) { return (j->fn->nlocals + k) * 8; }
/* Box the (sign-extended) int32 in r. */
static GEN void box_int(J *j, int r) {
  SLLI(j, r, r, 32);
  SRLI(j, r, r, 32);
  OR(j, r, r, R_INTBOX);
}
static GEN void box_bool(J *j, int r) { OR(j, r, r, R_FALSE); }

/* The virtual operand stack. Within straight-line code, the top entries of
 * the operand stack need not be in the frame: slot k in [pb, depth) is
 * "pending" and its value is in register preg(k) (P_REG), in a local
 * (P_LOCAL) or a constant (P_CONST). Pending slots are flushed to the frame
 * before every op that may read the frame (helper calls) or leave the
 * straight-line code (jumps, jump targets), and the deopt stub of an op
 * materializes the pending slots of the op's start. There are at most NPOOL
 * pending slots, so their registers are distinct. */
enum { P_MEM, P_REG, P_LOCAL, P_CONST };
#define NPOOL 8
static const int pool[NPOOL] = {A4, A5, A6, A7, T2, T3, T4, T5};
static int preg(int k) { return pool[k % NPOOL]; }

static GEN void load_local(J *j, int rd, int l) {
  if (l < NLREG) ADDI(j, rd, loc_regs[l], 0);
  else LDX(j, rd, R_SLOTS, local_off(l));
}
static GEN void load_const(J *j, int rd, Value v) {
  if (is_int(v)) {
    LI(j, rd, as_int(v));
    box_int(j, rd);
  } else {
    LI(j, rd, (int64_t)v);
  }
}
static GEN void load_stack(J *j, int rd, int k) {
  /* without virt, every slot of the op is in the frame */
  if (k < j->pb || !j->virt) LDX(j, rd, R_SLOTS, stack_off(j, k));
  else if (j->pkind[k] == P_REG) ADDI(j, rd, preg(k), 0);
  else if (j->pkind[k] == P_LOCAL) load_local(j, rd, (int)j->parg[k]);
  else load_const(j, rd, (Value)j->parg[k]);
}
static void set_pending(J *j, int k, int kind, int64_t arg) {
  j->pkind[k] = (uint8_t)kind;
  j->parg[k] = arg;
  if (k < j->pb) j->pb = k;
}
static GEN void store_stack(J *j, int rs, int k, int type) {
  if (j->virt) {
    ADDI(j, preg(k), rs, 0);
    set_pending(j, k, P_REG, 0);
  } else { /* nothing is pending (gen_step resets pb after the op) */
    SDX(j, rs, R_SLOTS, stack_off(j, k));
  }
  j->stype[k] = (uint8_t)type;
  j->ssrc[k] = -1;
}
/* Write the pending slot k (of the given kind) to the frame. */
static GEN void materialize(J *j, int k, int kind, int64_t arg) {
  int r = T1;
  if (kind == P_REG) r = preg(k);
  else if (kind == P_LOCAL && arg < NLREG) r = loc_regs[arg];
  else if (kind == P_LOCAL) LDX(j, T1, R_SLOTS, local_off((int)arg));
  else load_const(j, T1, (Value)arg);
  SDX(j, r, R_SLOTS, stack_off(j, k));
}
/* Flush the pending slots below n (there are at most NPOOL). */
static GEN void flush_below(J *j, int n) {
  int c = n - j->pb;
  if (c > NPOOL) c = NPOOL;
  for (int i = 0; i < c; i++) materialize(j, j->pb + i, j->pkind[j->pb + i], j->parg[j->pb + i]);
  if (j->pb < n) j->pb = n;
}

/* We learned that stack slot k has type t; if it was loaded from a local
 * that hasn't been overwritten since, the local has that type too. */
static GEN void refine(J *j, int k, int t) {
  j->stype[k] = (uint8_t)t;
  if (j->ssrc[k] >= 0) j->ltype[j->ssrc[k]] = (uint8_t)t;
}

static GEN void forget_all(J *j) {
  memset(j->stype, AT_UNKNOWN, j->fn->max_stack);
  memset(j->ltype, AT_UNKNOWN, j->fn->nlocals ? j->fn->nlocals : 1);
  for (int k = 0; k < j->fn->max_stack; k++) j->ssrc[k] = -1;
}

/* Value in r (from stack slot k) must be an int32; unbox it in place. */
static GEN void guard_int(J *j, int r, int k) {
  if (j->stype[k] != AT_INT) {
    SRLI(j, T0, r, 48);
    deopt_if(j, BNE, T0, R_INTTAG);
    refine(j, k, AT_INT);
  }
  SEXT_W(j, r, r);
}

static GEN void guard_bool(J *j, int r, int k) {
  if (j->stype[k] == AT_BOOL) return;
  XOR(j, T0, r, R_FALSE); /* 0 or 1 if r is a boolean */
  SLTIU(j, T0, T0, 2);
  deopt_if(j, BEQ, T0, ZERO);
  refine(j, k, AT_BOOL);
}

/* Value in r must be an Array; replace r by the Array pointer. */
static GEN void guard_array(J *j, int r, int k) {
  if (j->stype[k] != AT_ARRAY) {
    SRLI(j, T0, r, 48);
    ADDI(j, T1, R_INTTAG, TAG_OBJ - TAG_INT);
    deopt_if(j, BNE, T0, T1);
  }
  SLLI(j, r, r, 16);
  SRLI(j, r, r, 16);
  if (j->stype[k] != AT_ARRAY) {
    LWU(j, T0, r, offsetof(Array, h.type));
    ADDI(j, T1, ZERO, OBJ_ARRAY);
    deopt_if(j, BNE, T0, T1);
    refine(j, k, AT_ARRAY);
  }
}

/* Load stack slot k as a double into freg (converting int32 if needed). */
static GEN void load_double(J *j, int freg, int k) {
  load_stack(j, T1, k);
  if (j->stype[k] == AT_INT) {
    SEXT_W(j, T1, T1);
    FCVT_D_W(j, freg, T1);
    return;
  }
  if (j->stype[k] == AT_DOUBLE) {
    FMV_D_X(j, freg, T1);
    return;
  }
  SRLI(j, T0, T1, 48);
  int not_int = branch_fwd(j, BNE, T0, R_INTTAG);
  SEXT_W(j, T1, T1);
  FCVT_D_W(j, freg, T1);
  int done = jump_fwd(j);
  patch_here(j, not_int);
  deopt_if(j, BGEU, T0, R_INTTAG); /* not a number */
  FMV_D_X(j, freg, T1);
  patch_here(j, done);
}

/* Replace r by the canonical NaN if its tag would not read back as a double.
   RISC-V already produces canonical NaNs, but this integer-only check makes
   NaN-boxing safety independent of floating-point semantics. */
static GEN void canon_nan(J *j, int r) {
  int ok = branch_fwd(j, BLTU, r, R_INTBOX);
  LUI(j, r, 0x7ff8);
  SLLI(j, r, r, 36); /* CANON_NAN */
  patch_here(j, ok);
}


/* The checks of the loop facts f at a merge point (nothing is pending);
 * afterwards we know them. */
static GEN void check_facts(J *j, uint64_t f) {
  for (int l = 0; l < nfact(j); l++) {
    int t = fact(f, l);
    if (t == AT_UNKNOWN || t > AT_ARRAY) continue;
    load_local(j, A0, l);
    SRLI(j, T0, A0, 48);
    if (t == AT_INT) {
      deopt_if(j, BNE, T0, R_INTTAG);
    } else if (t == AT_DOUBLE) {
      deopt_if(j, BGEU, T0, R_INTTAG);
    } else if (t == AT_BOOL) {
      XOR(j, T0, A0, R_FALSE);
      SLTIU(j, T0, T0, 2);
      deopt_if(j, BEQ, T0, ZERO);
    } else {
      ADDI(j, T1, R_INTTAG, TAG_OBJ - TAG_INT);
      deopt_if(j, BNE, T0, T1);
      SLLI(j, A0, A0, 16);
      SRLI(j, A0, A0, 16);
      LWU(j, T0, A0, offsetof(Array, h.type));
      ADDI(j, T1, ZERO, OBJ_ARRAY);
      deopt_if(j, BNE, T0, T1);
    }
    j->ltype[l] = (uint8_t)t;
  }
}

/* ======================================================================
 * Code generation for each bytecode
 * ==================================================================== */
enum { S_GENERIC, S_INT, S_DOUBLE, S_BOOL, S_ARRAY, S_NO_FEEDBACK };
static const char *strategy_names[] = {"generic", "int", "double", "bool", "array", "deopt"};

static bool double_ok(int op) {
  switch (op) {
  case OP_ADD: case OP_SUB: case OP_MUL: case OP_DIV: case OP_LT: case OP_LE: case OP_GT:
  case OP_GE: case OP_EQ: case OP_NE: case OP_SEQ: case OP_SNE: case OP_NEG: case OP_INC:
  case OP_DEC: case OP_TONUM:
    return true;
  }
  return false;
}

static bool collects_feedback(int op) {
  return is_binop(op) || (op >= OP_NEG && op <= OP_DEC) || op == OP_JMP_IF_FALSE ||
         op == OP_JMP_IF_TRUE || op == OP_GET_ELEM || op == OP_SET_ELEM || op == OP_GET_LENGTH;
}

/* Pick how to compile the instruction at pc, from its type feedback. */
static int strategy(Function *fn, int pc) {
  int op = fn->code[pc], fb = fn->feedback[pc];
  if (!fb) return S_NO_FEEDBACK;
  switch (op) {
  case OP_GET_ELEM: case OP_SET_ELEM: case OP_GET_LENGTH:
    return fb == FB_ARRAY ? S_ARRAY : S_GENERIC;
  case OP_JMP_IF_FALSE: case OP_JMP_IF_TRUE: case OP_NOT:
    if (fb == FB_BOOL) return S_BOOL;
    return fb == FB_INT ? S_INT : S_GENERIC;
  }
  if (fb == FB_INT) return S_INT;
  if (fb && !(fb & ~(FB_INT | FB_DOUBLE)) && double_ok(op)) return S_DOUBLE;
  return S_GENERIC;
}

/* Compare kinds as (branch funct3, swap operands). */
static void compare_cond(int op, int *f3, bool *swap) {
  *swap = false;
  switch (op) {
  case OP_LT: *f3 = BLT; break;
  case OP_GE: *f3 = BGE; break;
  case OP_GT: *f3 = BLT; *swap = true; break;
  case OP_LE: *f3 = BGE; *swap = true; break;
  case OP_EQ: case OP_SEQ: *f3 = BEQ; break;
  default: *f3 = BNE; break;
  }
}

/* Binary operation by strategy (see gen_binop). */
static GEN void gen_binop_int(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  /* For a fused compare+branch: jump to target if the result is
   * `jump_when`. */
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  load_stack(j, A0, ka);
  load_stack(j, A1, kb);
  guard_int(j, A0, ka);
  guard_int(j, A1, kb);
  if (is_compare(op)) {
    int f3;
    bool swap;
    compare_cond(op, &f3, &swap);
    int x = swap ? A1 : A0, y = swap ? A0 : A1;
    if (fused) {
      /* skip the jump when the condition differs from jump_when */
      jump_to_pc_unless(j, jump_when ? f3 ^ 1 : f3, x, y, branch_target);
      return;
    }
    /* materialize as 0/1 */
    if (f3 == BLT) SLT(j, A3, x, y);
    else if (f3 == BGE) { SLT(j, A3, x, y); XORI(j, A3, A3, 1); }
    else { XOR(j, A3, x, y); if (f3 == BEQ) SLTIU(j, A3, A3, 1); else SLTU(j, A3, ZERO, A3); }
    box_bool(j, A3);
    store_stack(j, A3, ka, AT_BOOL);
    return;
  }
  switch (op) {
  case OP_ADD: case OP_SUB:
    /* compute exactly in 64 bits and in 32 bits; differ => overflow */
    if (op == OP_ADD) { ADD(j, A2, A0, A1); ADDW(j, A3, A0, A1); }
    else { SUB(j, A2, A0, A1); SUBW(j, A3, A0, A1); }
    deopt_if(j, BNE, A2, A3);
    break;
  case OP_MUL: {
    MUL(j, A2, A0, A1);
    SEXT_W(j, A3, A2);
    deopt_if(j, BNE, A2, A3);
    int nonzero = branch_fwd(j, BNE, A3, ZERO); /* 0 * negative = -0 */
    OR(j, T0, A0, A1);
    deopt_if(j, BLT, T0, ZERO);
    patch_here(j, nonzero);
    break;
  }
  case OP_DIV: {
    deopt_if(j, BEQ, A1, ZERO);
    REM(j, A2, A0, A1);
    deopt_if(j, BNE, A2, ZERO); /* not exact */
    int nonzero = branch_fwd(j, BNE, A0, ZERO); /* 0 / negative = -0 */
    deopt_if(j, BLT, A1, ZERO);
    patch_here(j, nonzero);
    DIV(j, A2, A0, A1);
    SEXT_W(j, A3, A2);
    deopt_if(j, BNE, A2, A3); /* INT_MIN / -1 */
    break;
  }
  case OP_MOD: {
    deopt_if(j, BEQ, A1, ZERO);
    REM(j, A3, A0, A1);
    int nonzero = branch_fwd(j, BNE, A3, ZERO); /* -4 % 2 = -0 */
    deopt_if(j, BLT, A0, ZERO);
    patch_here(j, nonzero);
    break;
  }
  case OP_BAND: AND(j, A3, A0, A1); break;
  case OP_BOR: OR(j, A3, A0, A1); break;
  case OP_BXOR: XOR(j, A3, A0, A1); break;
  case OP_SHL: SLLW(j, A3, A0, A1); break;
  case OP_SHR: SRAW(j, A3, A0, A1); break;
  case OP_USHR:
    SRLW(j, A3, A0, A1);
    deopt_if(j, BLT, A3, ZERO); /* result >= 2^31 isn't an int32 */
    break;
  }
  box_int(j, A3);
  store_stack(j, A3, ka, AT_INT);
}

static GEN void gen_binop_double(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  load_double(j, FT0, ka);
  load_double(j, FT1, kb);
  switch (op) {
  case OP_ADD: FADD_D(j, FT0, FT0, FT1); break;
  case OP_SUB: FSUB_D(j, FT0, FT0, FT1); break;
  case OP_MUL: FMUL_D(j, FT0, FT0, FT1); break;
  case OP_DIV: FDIV_D(j, FT0, FT0, FT1); break;
  default: {
    bool negate = op == OP_NE || op == OP_SNE;
    switch (op) {
    case OP_LT: FLT_D(j, A3, FT0, FT1); break;
    case OP_GT: FLT_D(j, A3, FT1, FT0); break;
    case OP_LE: FLE_D(j, A3, FT0, FT1); break;
    case OP_GE: FLE_D(j, A3, FT1, FT0); break;
    default: FEQ_D(j, A3, FT0, FT1); break;
    }
    if (fused) {
      bool jump_if_set = jump_when != negate;
      jump_to_pc_unless(j, jump_if_set ? BEQ : BNE, A3, ZERO, branch_target);
      return;
    }
    if (negate) XORI(j, A3, A3, 1);
    box_bool(j, A3);
    store_stack(j, A3, ka, AT_BOOL);
    return;
  }
  }
  FMV_X_D(j, A3, FT0);
  canon_nan(j, A3);
  store_stack(j, A3, ka, AT_DOUBLE);
}

static GEN void gen_binop_generic(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  LI(j, A0, op);
  load_stack(j, A1, ka);
  load_stack(j, A2, kb);
  call_helper(j, H_BINOP);
  if (fused) {
    jump_to_pc_unless(j, jump_when ? BEQ : BNE, A0, R_FALSE, branch_target);
    return;
  }
  store_stack(j, A0, ka, is_compare(op) ? AT_BOOL : AT_UNKNOWN);
}

/* Binary operation. a = slot d-2, b = slot d-1, result -> slot d-2.
 * If branch_op is a conditional jump, the comparison is fused with it. */
static GEN void gen_binop(J *j, int pc, int op, int d, int branch_op, int branch_target) {
  int s = strategy(j->fn, pc);
  if (s == S_INT) gen_binop_int(j, op, d, branch_op, branch_target);
  else if (s == S_DOUBLE) gen_binop_double(j, op, d, branch_op, branch_target);
  else gen_binop_generic(j, op, d, branch_op, branch_target);
}

static GEN void gen_unop_int(J *j, int op, int d) {
  int k = d - 1;
  load_stack(j, A0, k);
  guard_int(j, A0, k);
  switch (op) {
  case OP_NEG:
    deopt_if(j, BEQ, A0, ZERO); /* -0 */
    SUB(j, A2, ZERO, A0);
    SEXT_W(j, A3, A2);
    deopt_if(j, BNE, A2, A3); /* -INT_MIN */
    break;
  case OP_INC: case OP_DEC:
    ADDI(j, A2, A0, op == OP_INC ? 1 : -1);
    ADDIW(j, A3, A0, op == OP_INC ? 1 : -1);
    deopt_if(j, BNE, A2, A3);
    break;
  case OP_BNOT: XORI(j, A3, A0, -1); break;
  case OP_TONUM: ADDI(j, A3, A0, 0); break;
  case OP_NOT:
    SLTIU(j, A3, A0, 1);
    box_bool(j, A3);
    store_stack(j, A3, k, AT_BOOL);
    return;
  }
  box_int(j, A3);
  store_stack(j, A3, k, AT_INT);
}

static GEN void gen_unop_bool(J *j, int d) { /* OP_NOT */
  int k = d - 1;
  load_stack(j, A0, k);
  guard_bool(j, A0, k);
  XORI(j, A3, A0, 1);
  store_stack(j, A3, k, AT_BOOL);
}

static GEN void gen_unop_double(J *j, int op, int d) {
  int k = d - 1;
  if (op == OP_TONUM) {
    if (j->stype[k] == AT_INT || j->stype[k] == AT_DOUBLE) return;
    load_stack(j, A0, k);
    SRLI(j, T0, A0, 48);
    deopt_if(j, BLTU, R_INTTAG, T0); /* tag > 0xFFF9: not a number */
    return;
  }
  load_double(j, FT0, k);
  if (op == OP_NEG) {
    FNEG_D(j, FT0, FT0);
  } else {
    ADDI(j, T0, ZERO, 1);
    FCVT_D_W(j, FT1, T0);
    if (op == OP_INC) FADD_D(j, FT0, FT0, FT1);
    else FSUB_D(j, FT0, FT0, FT1);
  }
  FMV_X_D(j, A3, FT0);
  canon_nan(j, A3);
  store_stack(j, A3, k, AT_DOUBLE);
}

static GEN void gen_unop_generic(J *j, int op, int d) {
  int k = d - 1;
  LI(j, A0, op);
  load_stack(j, A1, k);
  call_helper(j, H_UNOP);
  store_stack(j, A0, k, op == OP_NOT ? AT_BOOL : AT_UNKNOWN);
}

static GEN void gen_unop(J *j, int pc, int op, int d) {
  int s = strategy(j->fn, pc);
  if (s == S_INT) gen_unop_int(j, op, d);
  else if (s == S_BOOL) gen_unop_bool(j, d);
  else if (s == S_DOUBLE) gen_unop_double(j, op, d);
  else gen_unop_generic(j, op, d);
}

static GEN void gen_cond_jump(J *j, int pc, int op, int d, int target) {
  int k = d - 1;
  int s = strategy(j->fn, pc);
  bool jump_when = op == OP_JMP_IF_TRUE;
  load_stack(j, A0, k);
  if (s == S_BOOL || j->stype[k] == AT_BOOL) {
    guard_bool(j, A0, k);
    /* A0 == V_FALSE means false */
    jump_to_pc_unless(j, jump_when ? BEQ : BNE, A0, R_FALSE, target);
  } else if (s == S_INT) {
    guard_int(j, A0, k);
    jump_to_pc_unless(j, jump_when ? BEQ : BNE, A0, ZERO, target);
  } else {
    call_helper(j, H_TRUTHY);
    ANDI(j, A0, A0, 0xff);
    jump_to_pc_unless(j, jump_when ? BEQ : BNE, A0, ZERO, target);
  }
}

static GEN void gen_get_elem(J *j, int pc, int d) {
  int ka = d - 2, ki = d - 1;
  load_stack(j, A0, ka);
  load_stack(j, A1, ki);
  if (strategy(j->fn, pc) != S_ARRAY) {
    call_helper(j, H_GET_ELEM);
    store_stack(j, A0, ka, AT_UNKNOWN);
    return;
  }
  guard_array(j, A0, ka);
  guard_int(j, A1, ki);
  LWU(j, T0, A0, offsetof(Array, len));
  SLLI(j, A1, A1, 32); /* zero-extend: negative indices become huge */
  SRLI(j, A1, A1, 32);
  deopt_if(j, BGEU, A1, T0); /* bounds check */
  LD(j, T0, A0, offsetof(Array, data));
  SLLI(j, A1, A1, 3);
  ADD(j, T0, T0, A1);
  LD(j, A3, T0, 0);
  store_stack(j, A3, ka, AT_UNKNOWN);
}

static GEN void gen_set_elem(J *j, int pc, int d) {
  int ka = d - 3, ki = d - 2, kv = d - 1;
  load_stack(j, A0, ka);
  load_stack(j, A1, ki);
  load_stack(j, A2, kv);
  int vtype = j->stype[kv];
  if (strategy(j->fn, pc) != S_ARRAY) {
    call_helper(j, H_SET_ELEM);
    store_stack(j, A0, ka, vtype);
    return;
  }
  guard_array(j, A0, ka);
  guard_int(j, A1, ki);
  LWU(j, T0, A0, offsetof(Array, len));
  SLLI(j, A1, A1, 32);
  SRLI(j, A1, A1, 32);
  deopt_if(j, BGEU, A1, T0);
  LD(j, T0, A0, offsetof(Array, data));
  SLLI(j, A1, A1, 3);
  ADD(j, T0, T0, A1);
  SD(j, A2, T0, 0);
  store_stack(j, A2, ka, vtype);
}

/* The inline caches are data-driven: the code reads the IC (whose address is
 * a constant) and stays immutable; a miss calls the runtime, which updates it.
 * Branches to the miss path (`miss[0..n)`) are returned in `miss`. Leaves the
 * object pointer in T0 on the hit path. */
static GEN int gen_ic_check(J *j, int obj, int ic, int *miss) {
  int n = 0;
  SRLI(j, T0, obj, 48);
  ADDI(j, T1, R_INTTAG, TAG_OBJ - TAG_INT);
  miss[n++] = branch_fwd(j, BNE, T0, T1);
  SLLI(j, T0, obj, 16);
  SRLI(j, T0, T0, 16);
  LWU(j, T1, T0, offsetof(Object, h.type));
  ADDI(j, A3, ZERO, OBJ_OBJECT);
  miss[n++] = branch_fwd(j, BNE, T1, A3);
  LD(j, T1, T0, offsetof(Object, shape));
  LD(j, A3, ic, offsetof(IC, shape));
  miss[n++] = branch_fwd(j, BNE, T1, A3);
  return n;
}

static GEN void gen_get_prop(J *j, int pc, int d) {
  int k = d - 1, miss[4];
  load_stack(j, A0, k);
  LI(j, A1, (int64_t)(uintptr_t)&j->fn->ics[read_u16(j->fn->code + pc + 1)]);
  int n = gen_ic_check(j, A0, A1, miss);
  LD(j, A3, A1, offsetof(IC, next));
  miss[n++] = branch_fwd(j, BNE, A3, ZERO);
  LWU(j, A3, A1, offsetof(IC, slot));
  LD(j, T0, T0, offsetof(Object, slots));
  SLLI(j, A3, A3, 3);
  ADD(j, T0, T0, A3);
  LD(j, A0, T0, 0);
  int done = jump_fwd(j);
  for (int i = 0; i < n; i++) patch_here(j, miss[i]);
  call_helper(j, H_GET_PROP);
  patch_here(j, done);
  store_stack(j, A0, k, AT_UNKNOWN);
}

static GEN void gen_set_prop(J *j, int pc, int d) {
  int ko = d - 2, kv = d - 1, miss[3];
  int vtype = j->stype[kv];
  load_stack(j, A0, ko);
  LI(j, A1, (int64_t)(uintptr_t)&j->fn->ics[read_u16(j->fn->code + pc + 1)]);
  load_stack(j, A2, kv);
  int n = gen_ic_check(j, A0, A1, miss);
  LWU(j, A3, A1, offsetof(IC, slot));
  LD(j, T1, T0, offsetof(Object, slots));
  SLLI(j, A3, A3, 3);
  ADD(j, T1, T1, A3);
  SD(j, A2, T1, 0);
  LD(j, A3, A1, offsetof(IC, next));
  int same = branch_fwd(j, BEQ, A3, ZERO);
  SD(j, A3, T0, offsetof(Object, shape)); /* a cached add */
  patch_here(j, same);
  ADDI(j, A0, A2, 0);
  int done = jump_fwd(j);
  for (int i = 0; i < n; i++) patch_here(j, miss[i]);
  call_helper(j, H_SET_PROP);
  patch_here(j, done);
  store_stack(j, A0, ko, vtype);
}

static GEN void gen_obj_op(J *j, int pc, int d) {
  int op = j->fn->code[pc];
  if (op == OP_NEW_OBJECT) {
    call_helper(j, H_NEW_OBJECT);
    store_stack(j, A0, d, AT_UNKNOWN);
  } else if (op == OP_GET_PROP) {
    gen_get_prop(j, pc, d);
  } else {
    gen_set_prop(j, pc, d);
  }
}

static GEN void gen_get_length(J *j, int pc, int d) {
  int k = d - 1;
  load_stack(j, A0, k);
  if (strategy(j->fn, pc) != S_ARRAY) {
    call_helper(j, H_GET_LENGTH);
    store_stack(j, A0, k, AT_UNKNOWN);
    return;
  }
  guard_array(j, A0, k);
  LWU(j, A3, A0, offsetof(Array, len));
  box_int(j, A3);
  store_stack(j, A3, k, AT_INT);
}

/* Prologue (entry point), deopt exit and epilogue. The entry is called as
 *   int entry(Frame *f, void *native_target)
 * and jumps straight to native_target, which is pc 0 for a normal call or
 * a loop header for OSR. */
static GEN void gen_prologue(J *j) {
  static const int saved[] = {RA, S1, S2, S3, S4, S5, S6, S7, S0, S8, S9, S10, S11};
  ADDI(j, SP, SP, -112);
  for (int i = 0; i < 13; i++) SD(j, saved[i], SP, i * 8);
  ADDI(j, R_FRAME, A0, 0);
  LD(j, R_SLOTS, A0, offsetof(Frame, slots));
  LI(j, R_INTBOX, (int64_t)INT_BOX);
  LI(j, R_FALSE, (int64_t)V_FALSE);
  LI(j, R_INTTAG, TAG_INT);
  LI(j, R_HELPERS, (int64_t)(uintptr_t)helpers);
  LI(j, R_GLOBALS, (int64_t)(uintptr_t)vm_globals);
  fill_locals(j);
  JALR(j, ZERO, A1, 0);

  /* deopt_exit: t0 = bytecode pc, t1 = stack depth */
  j->deopt_exit = j->len;
  spill_locals(j);
  SW(j, T0, R_FRAME, offsetof(Frame, pc));
  SW(j, T1, R_FRAME, offsetof(Frame, sp));
  ADDI(j, A0, ZERO, 1);
  j->epilogue = j->len;
  for (int i = 0; i < 13; i++) LD(j, saved[i], SP, i * 8);
  ADDI(j, SP, SP, 112);
  JALR(j, ZERO, RA, 0);
}

static void print_feedback(FILE *out, int fb) {
  static const char *names[] = {"int", "dbl", "bool", "arr", "other"};
  fputc('{', out);
  bool first = true;
  for (int i = 0; i < 5; i++)
    if (fb & (1 << i)) {
      fprintf(out, "%s%s", first ? "" : ",", names[i]);
      first = false;
    }
  fputc('}', out);
}

static void dump(J *j, JitCode *jc) {
  Function *fn = j->fn;
  FILE *out = stderr;
  uint32_t *code = jc->mem;
  fprintf(out, "== RV64 code for %s (%d insns, %d guards) ==\n", fn->name, j->len,
          j->nguards_total);
  int start = 0;
  for (int pc = 0; pc <= fn->code_len; pc++) {
    if (pc < fn->code_len && j->pc_map[pc] < 0) continue;
    int end = pc < fn->code_len ? j->pc_map[pc] : j->len;
    for (int i = start; i < end; i++) {
      fprintf(out, "    %4x:  %08x  ", i * 4, code[i]);
      rv_disasm(out, code[i], (uint64_t)i * 4);
      fputc('\n', out);
    }
    if (pc == fn->code_len) break;
    fprintf(out, "  ;");
    disasm_insn(out, fn, pc);
    int op = fn->code[pc];
    if (collects_feedback(op)) {
      fprintf(out, "   feedback=");
      print_feedback(out, fn->feedback[pc]);
      fprintf(out, " -> %s", strategy_names[strategy(fn, pc)]);
    }
    fputc('\n', out);
    start = end;
  }
}


static GEN void gen_const(J *j, Value v, int d) {
  set_pending(j, d, P_CONST, (int64_t)v);
  j->stype[d] = is_int(v) ? AT_INT : is_double(v) ? AT_DOUBLE : is_bool(v) ? AT_BOOL : AT_UNKNOWN;
  j->ssrc[d] = -1;
}

static GEN void gen_dup(J *j, int d) {
  load_stack(j, preg(d), d - 1);
  set_pending(j, d, P_REG, 0);
  j->stype[d] = j->stype[d - 1];
  j->ssrc[d] = j->ssrc[d - 1];
}

static GEN void gen_dup2(J *j, int d) {
  for (int i = 0; i < 2; i++) {
    load_stack(j, preg(d + i), d - 2 + i);
    set_pending(j, d + i, P_REG, 0);
    j->stype[d + i] = j->stype[d - 2 + i];
    j->ssrc[d + i] = j->ssrc[d - 2 + i];
  }
}

static GEN void gen_get_local(J *j, int l, int d) {
  set_pending(j, d, P_LOCAL, l);
  j->stype[d] = j->ltype[l];
  j->ssrc[d] = l;
}

static GEN void gen_set_local(J *j, int l, int d) {
  /* pending copies of the old value of l get their own register */
  int c = d - 1 - j->pb;
  if (c > NPOOL) c = NPOOL;
  for (int i = 0; i < c; i++) {
    int k = j->pb + i;
    if (j->pkind[k] == P_LOCAL && j->parg[k] == l) {
      load_local(j, preg(k), l);
      j->pkind[k] = P_REG;
    }
  }
  if (l < NLREG) load_stack(j, loc_regs[l], d - 1);
  else {
    load_stack(j, T0, d - 1);
    SDX(j, T0, R_SLOTS, local_off(l));
  }
  for (int k = 0; k < d - 1; k++)
    if (j->ssrc[k] == l) j->ssrc[k] = -1;
  j->ltype[l] = j->stype[d - 1];
}

static GEN void gen_get_global(J *j, int g, int d) {
  LDX(j, T0, R_GLOBALS, g * 8);
  store_stack(j, T0, d, AT_UNKNOWN);
}

static GEN void gen_set_global(J *j, int g, int d) {
  load_stack(j, T0, d - 1);
  SDX(j, T0, R_GLOBALS, g * 8);
}

static GEN void gen_call(J *j, int argc, int d) {
  int k = d - 1 - argc;
  ADDI(j, A0, R_FRAME, 0);
  LI(j, A1, j->fn->nlocals + k);
  LI(j, A2, argc);
  call_helper(j, H_CALL);
  store_stack(j, A0, k, AT_UNKNOWN);
}

static GEN void gen_return(J *j, int d) {
  load_stack(j, A0, d - 1);
  SD(j, A0, R_FRAME, offsetof(Frame, ret));
  ADDI(j, A0, ZERO, 0);
  jump_back(j, j->epilogue);
}

static GEN void gen_new_array(J *j, int n, int d) {
  int k = d - n;
  LI(j, T0, stack_off(j, k));
  ADD(j, A0, R_SLOTS, T0);
  LI(j, A1, n);
  call_helper(j, H_NEW_ARRAY);
  store_stack(j, A0, k, AT_UNKNOWN);
}

/* The code of the instruction op at pc (operand stack depth d). Returns the
 * size of a conditional jump fused into it (or 0). */
static GEN int gen_insn(J *j, int pc, int op, int d) {
  Function *fn = j->fn;
  int next = pc + op_size(op);
  const uint8_t *arg = fn->code + pc + 1;
  if (collects_feedback(op) && !fn->feedback[pc]) {
    /* The interpreter never executed this instruction, so we know nothing
     * about its types. Rather than compiling a slow generic version that
     * would stay forever, deoptimize if we ever get here: the interpreter
     * then gathers feedback and we recompile. ("soft deopt") */
    deopt_if(j, BEQ, ZERO, ZERO);
    return 0;
  }
  switch (op) {
  case OP_CONST: gen_const(j, fn->consts[read_u16(arg)], d); break;
  case OP_POP: break;
  case OP_DUP: gen_dup(j, d); break;
  case OP_DUP2: gen_dup2(j, d); break;
  case OP_GET_LOCAL: gen_get_local(j, read_u16(arg), d); break;
  case OP_SET_LOCAL: gen_set_local(j, read_u16(arg), d); break;
  case OP_GET_GLOBAL: gen_get_global(j, read_u16(arg), d); break;
  case OP_SET_GLOBAL: gen_set_global(j, read_u16(arg), d); break;
  case OP_JMP: jump_to_pc(j, read_u16(arg)); break;
  case OP_JMP_IF_FALSE: case OP_JMP_IF_TRUE: gen_cond_jump(j, pc, op, d, read_u16(arg)); break;
  case OP_CALL: gen_call(j, arg[0], d); break;
  case OP_RETURN: gen_return(j, d); break;
  case OP_NEW_ARRAY: gen_new_array(j, read_u16(arg), d); break;
  case OP_GET_ELEM: gen_get_elem(j, pc, d); break;
  case OP_SET_ELEM: gen_set_elem(j, pc, d); break;
  case OP_GET_LENGTH: gen_get_length(j, pc, d); break;
  case OP_NEW_OBJECT: case OP_GET_PROP: case OP_SET_PROP:
    gen_obj_op(j, pc, d);
    break;
  default:
    if (is_binop(op)) {
      /* Fuse "compare; JMP_IF_*" unless something jumps between them. */
      int nop = next < fn->code_len ? fn->code[next] : -1;
      if (is_compare(op) && (nop == OP_JMP_IF_FALSE || nop == OP_JMP_IF_TRUE) &&
          !fn->is_target[next]) {
        gen_binop(j, pc, op, d, nop, read_u16(fn->code + next + 1));
        j->pc_map[next] = -1;
        next += op_size(nop);
      } else {
        gen_binop(j, pc, op, d, -1, 0);
      }
    } else {
      gen_unop(j, pc, op, d);
    }
  }
  return next - pc - op_size(op);
}

/* The deopt stub shared by the guards of the instruction at guard_pc:
 *   j over; stub: t0 = pc; t1 = depth; j deopt_exit; over: */
static GEN void gen_stub(J *j, int guard_pc) {
  if (!j->nguards) return;
  int over = jump_fwd(j);
  for (int i = 0; i < j->nguards; i++) patch_here(j, j->guards[i]);
  int c = j->fn->depth[guard_pc] - j->spb;
  if (c > NPOOL) c = NPOOL;
  for (int i = 0; i < c; i++) materialize(j, j->spb + i, j->spk[i], j->spa[i]);
  LI(j, T0, guard_pc);
  LI(j, T1, j->fn->depth[guard_pc]);
  jump_back(j, j->deopt_exit);
  patch_here(j, over);
}

/* How many of the top stack slots the op at pc (depth d) can take pending,
 * or -1 if it may read the frame (calls a helper) or leaves the
 * straight-line code, so that it needs all slots flushed. */
static GEN int virt_keep(J *j, int pc, int op, int d) {
  Function *fn = j->fn;
  if (collects_feedback(op) && !fn->feedback[pc]) return -1;
  int s = strategy(fn, pc);
  switch (op) {
  case OP_CONST: case OP_POP: case OP_DUP: case OP_DUP2: case OP_GET_LOCAL: case OP_SET_LOCAL:
  case OP_GET_GLOBAL: case OP_SET_GLOBAL:
    return d;
  case OP_JMP_IF_FALSE: case OP_JMP_IF_TRUE:
    return s == S_BOOL || s == S_INT || j->stype[d - 1] == AT_BOOL ? 1 : -1;
  case OP_GET_ELEM: case OP_SET_ELEM: case OP_GET_LENGTH:
    return s == S_ARRAY ? d : -1;
  case OP_JMP: case OP_CALL: case OP_RETURN: case OP_NEW_ARRAY: case OP_NEW_OBJECT:
  case OP_GET_PROP: case OP_SET_PROP:
    return -1;
  }
  if (is_binop(op)) {
    if (s != S_INT && s != S_DOUBLE) return -1;
    int next = pc + op_size(op), nop = next < fn->code_len ? fn->code[next] : -1;
    if (is_compare(op) && (nop == OP_JMP_IF_FALSE || nop == OP_JMP_IF_TRUE) &&
        !fn->is_target[next])
      return 2;
    return d;
  }
  return s == S_INT || s == S_BOOL || s == S_DOUBLE ? d : -1;
}

/* One iteration of the main loop: the code of the instruction at pc (if
 * reachable). Returns the number of bytecode bytes consumed. */
static GEN int gen_step(J *j, int pc) {
  Function *fn = j->fn;
  int op = fn->code[pc], size = op_size(op);
  j->pc_map[pc] = -1;
  int d = fn->depth[pc];
  if (d < 0) { /* unreachable */
    for (int i = 1; i < size; i++) j->pc_map[pc + i] = -1;
    j->falls = false;
    return size;
  }
  j->nguards = 0;
  if (j->pb > d) j->pb = d;
  if (fn->is_target[pc]) { /* control-flow merge point: the code before it flushed */
    if (j->falls) note_jump(j, pc);
    j->pb = d;
    forget_all(j);
  }
  j->pc_map[pc] = j->len;
  if (fn->is_target[pc]) check_facts(j, j->lf[pc]);
  j->head[pc] = j->len;
  int keep = virt_keep(j, pc, op, d);
  j->virt = keep >= 0;
  if (keep < 0) keep = 0;
  if (keep > NPOOL - 2) keep = NPOOL - 2; /* the op pushes at most 2 */
  flush_below(j, d - keep);
  j->spb = j->pb;
  int c = d - j->pb;
  if (c > NPOOL) c = NPOOL;
  for (int i = 0; i < c; i++) {
    j->spk[i] = j->pkind[j->pb + i];
    j->spa[i] = j->parg[j->pb + i];
  }
  size += gen_insn(j, pc, op, d);
  j->falls = op != OP_JMP && op != OP_RETURN;
  if (!j->virt) j->pb = INT_MAX; /* the op left nothing pending */
  int next = pc + size;
  if (next < fn->code_len && fn->is_target[next]) flush_below(j, fn->depth[next]);
  gen_stub(j, pc);
  for (int i = pc + 1; i < pc + size; i++) j->pc_map[i] = -1;
  return size;
}

/* Patch the jumps to bytecode pcs. */
static GEN void apply_fixups(J *j) {
  for (int i = 0; i < j->nfix; i++) {
    int target = j->pc_map[j->fix[i].target_pc];
    if (target < 0) j->failed = true; /* can't happen for verified bytecode */
    else patch_to(j, j->fix[i].at, target);
  }
}

/* Copy the code to executable memory. */
/* Make the instruction cache coherent with freshly written code in [start, end). */
static bool flush_icache(void *start, void *end) {
#if defined(__riscv)
  return __riscv_flush_icache(start, end, 0) == 0;
#else
  __builtin___clear_cache((char *)start, (char *)end);
  return true;
#endif
}

static GEN JitCode *install_code(J *j) {
  JitCode *jc = NULL;
  size_t size = (j->len * 4 + 4095) & ~(size_t)4095;
  void *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mem != MAP_FAILED) {
    memcpy(mem, j->buf, j->len * 4);
    /* W^X: make it executable only after writing it, then make the instruction cache
       coherent with the new code.  fence.i alone is not enough: the thread may migrate
       to another hart, so ask the kernel, and give up if it refuses. */
    if (mprotect(mem, size, PROT_READ | PROT_EXEC) != 0 ||
        !flush_icache(mem, (char *)mem + j->len * 4)) {
      munmap(mem, size);
      mem = MAP_FAILED;
    }
  }
  if (mem != MAP_FAILED) {
    jc = xmalloc(sizeof(JitCode));
    jc->mem = mem;
    jc->size = size;
    jc->code_len = j->len;
    jc->pc_map = xmalloc(j->fn->code_len * sizeof(int));
    for (int pc = 0; pc < j->fn->code_len; pc++)
      jc->pc_map[pc] = j->pc_map[pc] >= 0 ? j->pc_map[pc] * 4 : -1;
  }
  return jc;
}

/* One code generation pass with loop facts lf (recording the facts of the
 * jumps in nf); installs the code if `install`. */
static GEN JitCode *compile_pass(Function *fn, const uint64_t *lf, uint64_t *nf, bool install) {
  J j0 = {0}, *j = &j0;
  j->fn = fn;
  j->lf = lf;
  j->nf = nf;
  j->falls = true; /* the function entry knows nothing */
  j->pc_map = xmalloc(fn->code_len * sizeof(int));
  j->head = xmalloc(fn->code_len * sizeof(int));
  memset(j->head, 0xff, fn->code_len * sizeof(int));
  j->stype = xmalloc(fn->max_stack);
  j->ssrc = xmalloc(fn->max_stack * sizeof(int));
  j->ltype = xmalloc(fn->nlocals ? fn->nlocals : 1);
  j->pkind = xmalloc(fn->max_stack ? fn->max_stack : 1);
  j->parg = xmalloc((fn->max_stack ? fn->max_stack : 1) * sizeof(int64_t));
  memset(j->pkind, P_MEM, fn->max_stack ? fn->max_stack : 1);
  memset(j->parg, 0, (fn->max_stack ? fn->max_stack : 1) * sizeof(int64_t));
  forget_all(j);
  gen_prologue(j);

  for (int pc = 0; pc < fn->code_len;) pc += gen_step(j, pc);
  apply_fixups(j);
  JitCode *jc = j->failed || !install ? NULL : install_code(j);
  if (install && opt.trace_jit) {
    if (jc)
      fprintf(stderr, "[jit] compiled %s: %d bytecode bytes -> %d RV64 insns, %d guards\n",
              fn->name, fn->code_len, j->len, j->nguards_total);
    else
      fprintf(stderr, "[jit] failed to compile %s\n", fn->name);
  }
  if (jc && opt.dump_jit) dump(j, jc);
  free(j->pc_map);
  free(j->head);
  free(j->buf);
  free(j->fix);
  free(j->stype);
  free(j->ssrc);
  free(j->ltype);
  free(j->pkind);
  free(j->parg);
  return jc;
}

/* Compile with the loop facts that a first pass (without facts) finds, or
 * without facts if that fails. */
JitCode *jit_compile(Function *fn) {
  int n = fn->code_len;
  uint64_t *lf = xmalloc(n * sizeof(uint64_t)), *nf = xmalloc(n * sizeof(uint64_t));
  memset(lf, 0, n * sizeof(uint64_t));
  memset(nf, 0xff, n * sizeof(uint64_t));
  compile_pass(fn, lf, nf, false);
  for (int pc = 0; pc < n; pc++) {
    uint64_t f = 0;
    for (int l = 0; l < NFACT; l++)
      if (fact(nf[pc], l) != 15) f |= (uint64_t)fact(nf[pc], l) << (4 * l);
    lf[pc] = f;
  }
  JitCode *jc = compile_pass(fn, lf, nf, true);
  if (!jc) {
    memset(lf, 0, n * sizeof(uint64_t));
    jc = compile_pass(fn, lf, nf, true);
  }
  free(lf);
  free(nf);
  return jc;
}

bool jit_has_entry(JitCode *jc, int pc) { return jc->pc_map[pc] >= 0; }

int jit_enter(JitCode *jc, Frame *f, int pc) {
  int (*entry)(Frame *, void *) = (int (*)(Frame *, void *))jc->mem;
  return entry(f, (char *)jc->mem + jc->pc_map[pc]);
}
