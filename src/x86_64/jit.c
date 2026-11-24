/* The x86-64 JIT compiler (unverified; the verified target is RV64, see
 * ../jit.c and proofs/).
 *
 * This is a port of ../jit.c and keeps its design exactly: JIT code uses the
 * interpreter's frame layout, each bytecode instruction loads its operands
 * from the frame (the first NLREG locals live in registers and are spilled
 * before helper calls and deopt), computes and stores the result back, so OSR is a jump to
 * the native address of a loop header and deopt is "record pc and stack
 * depth, return". Type speculation, guard elimination and the deopt stubs
 * are the same; see ../jit.c for the full description. The bytecode-level
 * logic (strategy(), abstract types) is a copy of ../jit.c's, which must not
 * be refactored without re-checking the RV64 proofs, so keep the two in sync.
 *
 * Differences from RV64 that the code below has to respect:
 *   - idiv traps on division by zero and on INT_MIN / -1 (in the operand
 *     width), so the divisor is checked first and we divide in 64 bits.
 *   - Integer overflow is detected with the OF flag (jo) instead of
 *     comparing a 64-bit and a 32-bit result.
 *   - ucomisd sets ZF/PF/CF for unordered operands; comparisons are chosen so
 *     that NaN operands give false (a < b is "b above a").
 *   - The default NaN is 0xFFF8..., so canon_nan after every FP operation is
 *     what keeps NaN-boxing sound.
 *   - The stack must be 16-byte aligned at calls into C helpers.
 *
 * Register conventions inside JIT code (all callee-saved in the SysV ABI, so
 * they survive calls into C helpers):
 *   rbx = frame slots   rbp = Frame*   r12..r15 = the first NLREG locals
 * rax, rcx, rdx, rsi, rdi, r10, r11, xmm0 and xmm1 are scratch. The helper
 * table and vm_globals are addressed absolutely (the binary is not PIE and the
 * small code model keeps static data below 2^31, so a disp32 reaches them);
 * INT_BOX and V_FALSE are loaded into a scratch register where needed.
 */
#include "../js.h"

#include <limits.h>
#include <stdlib.h>
#include <sys/mman.h>

bool jit_supported(void) {
#if defined(__x86_64__)
  return true;
#else
  return false;
#endif
}

/* ======================================================================
 * Instruction encoding
 * ==================================================================== */
enum { RAX, RCX, RDX, RBX, RSP, RBP, RSI, RDI, R8, R9, R10, R11, R12, R13, R14, R15 };
enum { XMM0, XMM1 };
/* Condition codes (the low nibble of Jcc/SETcc). cc ^ 1 is the negation. */
enum {
  CC_O = 0x0, CC_NO, CC_B, CC_AE, CC_E, CC_NE, CC_BE, CC_A,
  CC_S, CC_NS, CC_P, CC_NP, CC_L, CC_GE, CC_LE, CC_G,
  CC_ALWAYS = -1,
};
/* The /digit of the group-1 ALU instructions; opcode (op << 3) | 1 is the
 * "op r/m, reg" form. */
enum { ALU_ADD = 0, ALU_OR = 1, ALU_AND = 4, ALU_SUB = 5, ALU_XOR = 6, ALU_CMP = 7 };
enum { SH_SHL = 4, SH_SHR = 5, SH_SAR = 7 };

#define R_SLOTS RBX
#define R_FRAME RBP
#define T0 R11
#define T1 R10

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

#define GEN __attribute__((noipa))

typedef struct J {
  Function *fn;
  uint8_t *buf;
  int len, cap;
  int *pc_map; /* bytecode pc -> byte offset */
  struct { int at, target_pc; } *fix; /* at = offset of a rel32 field */
  int nfix, cap_fix;
  int deopt_exit, epilogue; /* byte offsets */
  int guards[64], nguards;  /* rel32 fields of the guard branches of the current op */
  int nguards_total;
  /* abstract state */
  uint8_t *stype; /* per operand stack slot */
  int *ssrc;      /* local the stack slot was loaded from (or -1) */
  uint8_t *ltype; /* per local */
  bool failed;
  /* loop facts (see check_facts) */
  const uint64_t *lf; /* per pc: assumed types of the first NFACT locals */
  uint64_t *nf;       /* per pc: the facts of the jumps seen to pc */
  int *head;          /* per pc: offset of the code after the fact checks, or -1 */
  bool falls;         /* the previous op may fall through */
  /* the virtual operand stack (see load_stack) */
  bool virt;      /* the current op may leave its results pending */
  int pb;         /* the slots in [pb, depth) are pending */
  uint8_t *pkind; /* per stack slot: P_* */
  int64_t *parg;  /* per stack slot: the local (P_LOCAL) or the value (P_CONST) */
  int spb;        /* snapshot of pb, pkind and parg at the start of the op (for its stub) */
  uint8_t spk[4]; /* NPOOL */
  int64_t spa[4];
} J;

static void put8(J *j, int b) {
  if (j->len == j->cap) {
    j->cap = j->cap ? j->cap * 2 : 4096;
    j->buf = xrealloc(j->buf, j->cap);
  }
  j->buf[j->len++] = (uint8_t)b;
}
static void put32(J *j, uint32_t v) {
  for (int i = 0; i < 4; i++) put8(j, (int)(v >> (8 * i)) & 0xff);
}
static void put64(J *j, uint64_t v) {
  for (int i = 0; i < 8; i++) put8(j, (int)(v >> (8 * i)) & 0xff);
}

/* [pfx] [REX] opcode ModRM [SIB] [disp]. opc > 0xff means a 0x0F xx opcode.
 * The r/m operand is the register rm if mem is false, else [rm + disp]. */
static void emit(J *j, int pfx, int w, int opc, int reg, bool mem, int rm, int32_t disp) {
  if (pfx) put8(j, pfx);
  int rex = 0x40 | w << 3 | (reg >> 3 & 1) << 2 | (rm >> 3 & 1);
  if (rex != 0x40) put8(j, rex);
  if (opc > 0xff) put8(j, opc >> 8);
  put8(j, opc & 0xff);
  if (!mem) {
    put8(j, 0xc0 | (reg & 7) << 3 | (rm & 7));
    return;
  }
  /* rbp/r13 as a base always need a displacement; rsp/r12 need a SIB byte. */
  int mod = disp == 0 && (rm & 7) != RBP ? 0 : disp >= -128 && disp < 128 ? 1 : 2;
  put8(j, mod << 6 | (reg & 7) << 3 | (rm & 7));
  if ((rm & 7) == RSP) put8(j, 0x24);
  if (mod == 1) put8(j, disp & 0xff);
  if (mod == 2) put32(j, (uint32_t)disp);
}

/* [REX] opcode ModRM SIB disp32 with the absolute address addr (below 2^31)
 * as the r/m operand: mod 00, rm 100 and SIB 0x25 (no base, no index). */
static void emit_abs(J *j, int w, int opc, int reg, uintptr_t addr) {
  int rex = 0x40 | w << 3 | (reg >> 3 & 1) << 2;
  if (rex != 0x40) put8(j, rex);
  put8(j, opc);
  put8(j, (reg & 7) << 3 | RSP);
  put8(j, 0x25);
  put32(j, (uint32_t)addr);
}

/* --- Integer ------------------------------------------------------------ */
static void MOV(J *j, int d, int s) { emit(j, 0, 1, 0x89, s, false, d, 0); }
static void MOV32(J *j, int d, int s) { emit(j, 0, 0, 0x89, s, false, d, 0); } /* zero-extends */
static void LOAD(J *j, int d, int base, int32_t off) { emit(j, 0, 1, 0x8b, d, true, base, off); }
static void LOAD32(J *j, int d, int base, int32_t off) { emit(j, 0, 0, 0x8b, d, true, base, off); }
static void STORE(J *j, int base, int32_t off, int s) { emit(j, 0, 1, 0x89, s, true, base, off); }
static void STORE32(J *j, int base, int32_t off, int s) { emit(j, 0, 0, 0x89, s, true, base, off); }
static void LOAD_ABS(J *j, int d, uintptr_t addr) { emit_abs(j, 1, 0x8b, d, addr); }
static void STORE_ABS(J *j, uintptr_t addr, int s) { emit_abs(j, 1, 0x89, s, addr); }
static void LEA(J *j, int d, int base, int32_t off) { emit(j, 0, 1, 0x8d, d, true, base, off); }
static void ALU(J *j, int op, int w, int d, int s) { emit(j, 0, w, op << 3 | 1, s, false, d, 0); }
static void ALUI(J *j, int op, int w, int d, int32_t imm) {
  if (imm >= -128 && imm < 128) {
    emit(j, 0, w, 0x83, op, false, d, 0);
    put8(j, imm & 0xff);
  } else {
    emit(j, 0, w, 0x81, op, false, d, 0);
    put32(j, (uint32_t)imm);
  }
}
static void TEST(J *j, int w, int a, int b) { emit(j, 0, w, 0x85, b, false, a, 0); }
static void IMUL(J *j, int w, int d, int s) { emit(j, 0, w, 0x0faf, d, false, s, 0); }
static void IDIV(J *j, int w, int s) { emit(j, 0, w, 0xf7, 7, false, s, 0); }
static void CQO(J *j) { put8(j, 0x48); put8(j, 0x99); }
static void NEG(J *j, int w, int r) { emit(j, 0, w, 0xf7, 3, false, r, 0); }
static void NOT(J *j, int w, int r) { emit(j, 0, w, 0xf7, 2, false, r, 0); }
static void SHIFT_CL(J *j, int kind, int w, int r) { emit(j, 0, w, 0xd3, kind, false, r, 0); }
static void SHIFTI(J *j, int kind, int w, int r, int sh) {
  emit(j, 0, w, 0xc1, kind, false, r, 0);
  put8(j, sh);
}
static void BTC(J *j, int r, int bit) { /* complement bit (64-bit) */
  emit(j, 0, 1, 0x0fba, 7, false, r, 0);
  put8(j, bit);
}
static void MOVSXD(J *j, int d, int s) { emit(j, 0, 1, 0x63, d, false, s, 0); }
/* setcc/movzx on a byte register: only al..bl, which need no REX prefix. */
static void SETCC(J *j, int cc, int r) { emit(j, 0, 0, 0x0f90 | cc, 0, false, r, 0); }
static void MOVZX8(J *j, int d, int s) { emit(j, 0, 0, 0x0fb6, d, false, s, 0); }
static void LI(J *j, int d, int64_t v) {
  if (v >= 0 && v <= 0xffffffffll) { /* mov r32, imm32 (zero-extends) */
    if (d >= 8) put8(j, 0x41);
    put8(j, 0xb8 | (d & 7));
    put32(j, (uint32_t)v);
  } else if (v == (int32_t)v) { /* mov r/m64, imm32 (sign-extends) */
    emit(j, 0, 1, 0xc7, 0, false, d, 0);
    put32(j, (uint32_t)v);
  } else { /* movabs */
    put8(j, 0x48 | (d >> 3 & 1));
    put8(j, 0xb8 | (d & 7));
    put64(j, (uint64_t)v);
  }
}
static void PUSH(J *j, int r) {
  if (r >= 8) put8(j, 0x41);
  put8(j, 0x50 | (r & 7));
}
static void POP(J *j, int r) {
  if (r >= 8) put8(j, 0x41);
  put8(j, 0x58 | (r & 7));
}
static void RET(J *j) { put8(j, 0xc3); }
static void JMP_R(J *j, int r) { emit(j, 0, 0, 0xff, 4, false, r, 0); }
static void CALL_ABS(J *j, uintptr_t addr) { emit_abs(j, 0, 0xff, 2, addr); }

/* --- SSE2 --------------------------------------------------------------- */
static void MOVQ_XR(J *j, int x, int r) { emit(j, 0x66, 1, 0x0f6e, x, false, r, 0); }
static void MOVQ_RX(J *j, int r, int x) { emit(j, 0x66, 1, 0x0f7e, x, false, r, 0); }
static void ADDSD(J *j, int d, int s) { emit(j, 0xf2, 0, 0x0f58, d, false, s, 0); }
static void MULSD(J *j, int d, int s) { emit(j, 0xf2, 0, 0x0f59, d, false, s, 0); }
static void SUBSD(J *j, int d, int s) { emit(j, 0xf2, 0, 0x0f5c, d, false, s, 0); }
static void DIVSD(J *j, int d, int s) { emit(j, 0xf2, 0, 0x0f5e, d, false, s, 0); }
static void CVTSI2SD32(J *j, int x, int r) { emit(j, 0xf2, 0, 0x0f2a, x, false, r, 0); }
static void UCOMISD(J *j, int a, int b) { emit(j, 0x66, 0, 0x0f2e, a, false, b, 0); }

/* --- Branches and jumps ------------------------------------------------ */
/* Emit a jump (cc = CC_ALWAYS) or conditional jump with a rel32 to be
 * patched; returns the offset of the rel32 field. */
static int branch_fwd(J *j, int cc) {
  if (cc == CC_ALWAYS) {
    put8(j, 0xe9);
  } else {
    put8(j, 0x0f);
    put8(j, 0x80 | cc);
  }
  put32(j, 0);
  return j->len - 4;
}
static int jump_fwd(J *j) { return branch_fwd(j, CC_ALWAYS); }
static void patch_to(J *j, int at, int target) {
  uint32_t rel = (uint32_t)(target - (at + 4));
  for (int i = 0; i < 4; i++) j->buf[at + i] = (uint8_t)(rel >> (8 * i));
}
static void patch_here(J *j, int at) { patch_to(j, at, j->len); }
static void jump_back(J *j, int target) { patch_to(j, jump_fwd(j), target); }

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

/* Jump (if cc) to the code of bytecode `target_pc` (patched at the end, or
 * now to the head of a loop whose facts we know). rel32 reaches everywhere,
 * so unlike RV64 no branch-over-jump is needed. */
static GEN void jump_to_pc_if(J *j, int cc, int target_pc) {
  note_jump(j, target_pc);
  if (j->head[target_pc] >= 0 && implies(j, j->lf[target_pc])) {
    patch_to(j, branch_fwd(j, cc), j->head[target_pc]);
    return;
  }
  if (j->nfix == j->cap_fix) {
    j->cap_fix = j->cap_fix ? j->cap_fix * 2 : 64;
    j->fix = xrealloc(j->fix, j->cap_fix * sizeof *j->fix);
  }
  j->fix[j->nfix].at = branch_fwd(j, cc);
  j->fix[j->nfix++].target_pc = target_pc;
}

/* A speculation guard: if (cc) deoptimize. All guards of an instruction
 * branch to a shared stub emitted after the instruction. */
static GEN void deopt_if(J *j, int cc) {
  if (j->nguards == 64) {
    j->failed = true;
    return;
  }
  j->guards[j->nguards++] = branch_fwd(j, cc);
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
#define NLREG 4
static const int loc_regs[NLREG] = {R12, R13, R14, R15};
static int nlreg(J *j) { return j->fn->nlocals < NLREG ? j->fn->nlocals : NLREG; }
static GEN void spill_locals(J *j) {
  for (int l = 0; l < nlreg(j); l++) STORE(j, R_SLOTS, l * 8, loc_regs[l]);
}
static GEN void fill_locals(J *j) {
  for (int l = 0; l < nlreg(j); l++) LOAD(j, loc_regs[l], R_SLOTS, l * 8);
}
/* Arguments in rdi, rsi, rdx; result in rax. */
static GEN void call_helper(J *j, int h) {
  spill_locals(j);
  CALL_ABS(j, (uintptr_t)&helpers[h]);
}

/* ======================================================================
 * Frame access, boxing, guards
 * ==================================================================== */
static int local_off(int i) { return i * 8; }
static int stack_off(J *j, int k) { return (j->fn->nlocals + k) * 8; }

/* The virtual operand stack. Within straight-line code, the top entries of
 * the operand stack need not be in the frame: slot k in [pb, depth) is
 * "pending" and its value is in register preg(k) (P_REG), in a local
 * (P_LOCAL) or a constant (P_CONST). Pending slots are flushed to the frame
 * before every op that may read the frame (helper calls) or leave the
 * straight-line code (jumps, jump targets), and the deopt stub of an op
 * materializes the pending slots of the op's start. There are at most NPOOL
 * pending slots, so their registers are distinct. The pool registers are
 * caller-saved (nothing is pending across a helper call) and no op that
 * runs with pending slots uses them as scratch registers. */
enum { P_MEM, P_REG, P_LOCAL, P_CONST };
#define NPOOL 4
static const int pool[NPOOL] = {RSI, RDI, R8, R9};
static int preg(int k) { return pool[k % NPOOL]; }

static GEN void load_local(J *j, int rd, int l) {
  if (l < NLREG) MOV(j, rd, loc_regs[l]);
  else LOAD(j, rd, R_SLOTS, local_off(l));
}
static GEN void load_const(J *j, int rd, Value v) {
  LI(j, rd, (int64_t)(is_int(v) ? mk_int(as_int(v)) : v));
}
static GEN void load_stack(J *j, int rd, int k) {
  /* without virt, every slot of the op is in the frame */
  if (k < j->pb || !j->virt) LOAD(j, rd, R_SLOTS, stack_off(j, k));
  else if (j->pkind[k] == P_REG) MOV(j, rd, preg(k));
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
    MOV(j, preg(k), rs);
    set_pending(j, k, P_REG, 0);
  } else { /* nothing is pending (gen_step resets pb after the op) */
    STORE(j, R_SLOTS, stack_off(j, k), rs);
  }
  j->stype[k] = (uint8_t)type;
  j->ssrc[k] = -1;
}
/* Write the pending slot k (of the given kind) to the frame. */
static GEN void materialize(J *j, int k, int kind, int64_t arg) {
  int r = T1;
  if (kind == P_REG) r = preg(k);
  else if (kind == P_LOCAL && arg < NLREG) r = loc_regs[arg];
  else if (kind == P_LOCAL) LOAD(j, T1, R_SLOTS, local_off((int)arg));
  else load_const(j, T1, (Value)arg);
  STORE(j, R_SLOTS, stack_off(j, k), r);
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

/* Tag (top 16 bits) of r into T0. */
static void tag_of(J *j, int r) {
  MOV(j, T0, r);
  SHIFTI(j, SH_SHR, 1, T0, 48);
}

/* Value in r (from stack slot k) must be an int32; unbox it in place
 * (sign-extended to 64 bits). */
static GEN void guard_int(J *j, int r, int k) {
  if (j->stype[k] != AT_INT) {
    tag_of(j, r);
    ALUI(j, ALU_CMP, 0, T0, TAG_INT);
    deopt_if(j, CC_NE);
    refine(j, k, AT_INT);
  }
  MOVSXD(j, r, r);
}

static GEN void guard_bool(J *j, int r, int k) {
  if (j->stype[k] == AT_BOOL) return;
  LI(j, T0, (int64_t)V_FALSE);
  ALU(j, ALU_XOR, 1, T0, r); /* 0 or 1 if r is a boolean */
  ALUI(j, ALU_CMP, 1, T0, 2);
  deopt_if(j, CC_AE);
  refine(j, k, AT_BOOL);
}

/* Value in r must be an Array; replace r by the Array pointer. */
static GEN void guard_array(J *j, int r, int k) {
  if (j->stype[k] != AT_ARRAY) {
    tag_of(j, r);
    ALUI(j, ALU_CMP, 0, T0, TAG_OBJ);
    deopt_if(j, CC_NE);
  }
  SHIFTI(j, SH_SHL, 1, r, 16);
  SHIFTI(j, SH_SHR, 1, r, 16);
  if (j->stype[k] != AT_ARRAY) {
    LOAD32(j, T0, r, offsetof(Array, h.type));
    ALUI(j, ALU_CMP, 0, T0, OBJ_ARRAY);
    deopt_if(j, CC_NE);
    refine(j, k, AT_ARRAY);
  }
}

/* The checks of the loop facts f at a merge point; afterwards we know them. */
static GEN void check_facts(J *j, uint64_t f) {
  for (int l = 0; l < nfact(j); l++) {
    int t = fact(f, l);
    if (t == AT_UNKNOWN || t > AT_ARRAY) continue;
    load_local(j, T1, l);
    if (t == AT_BOOL) {
      LI(j, T0, (int64_t)V_FALSE);
      ALU(j, ALU_XOR, 1, T0, T1);
      ALUI(j, ALU_CMP, 1, T0, 2);
      deopt_if(j, CC_AE);
    } else {
      tag_of(j, T1);
      ALUI(j, ALU_CMP, 0, T0, t == AT_ARRAY ? TAG_OBJ : TAG_INT);
      deopt_if(j, t == AT_DOUBLE ? CC_AE : CC_NE);
      if (t == AT_ARRAY) {
        SHIFTI(j, SH_SHL, 1, T1, 16);
        SHIFTI(j, SH_SHR, 1, T1, 16);
        LOAD32(j, T0, T1, offsetof(Array, h.type));
        ALUI(j, ALU_CMP, 0, T0, OBJ_ARRAY);
        deopt_if(j, CC_NE);
      }
    }
    j->ltype[l] = (uint8_t)t;
  }
}

/* Load stack slot k as a double into xmm register x (converting int32 if
 * needed). */
static GEN void load_double(J *j, int x, int k) {
  load_stack(j, T1, k);
  if (j->stype[k] == AT_INT) {
    CVTSI2SD32(j, x, T1);
    return;
  }
  if (j->stype[k] == AT_DOUBLE) {
    MOVQ_XR(j, x, T1);
    return;
  }
  tag_of(j, T1);
  ALUI(j, ALU_CMP, 0, T0, TAG_INT);
  int not_int = branch_fwd(j, CC_NE);
  CVTSI2SD32(j, x, T1);
  int done = jump_fwd(j);
  patch_here(j, not_int);
  deopt_if(j, CC_AE); /* flags of the cmp above: tag > TAG_INT, not a number */
  MOVQ_XR(j, x, T1);
  patch_here(j, done);
}

/* Replace r by the canonical NaN if its tag would not read back as a double.
 * Clobbers T0. */
static GEN void canon_nan(J *j, int r) {
  LI(j, T0, (int64_t)INT_BOX);
  ALU(j, ALU_CMP, 1, r, T0);
  int ok = branch_fwd(j, CC_B);
  LI(j, r, (int64_t)CANON_NAN);
  patch_here(j, ok);
}

/* Box the int32 in the low half of r (clobbers T0). */
static GEN void box_int(J *j, int r) {
  MOV32(j, r, r);
  LI(j, T0, (int64_t)INT_BOX);
  ALU(j, ALU_OR, 1, r, T0);
}
static GEN void box_bool(J *j, int r) {
  LI(j, T0, (int64_t)V_FALSE);
  ALU(j, ALU_OR, 1, r, T0);
}

/* rax = boxed (cc ? true : false). */
static void set_bool(J *j, int cc) {
  SETCC(j, cc, RAX);
  MOVZX8(j, RAX, RAX);
  box_bool(j, RAX);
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

/* Signed-integer condition of a comparison: "a <op> b" after cmp a, b. */
static int compare_cc(int op) {
  switch (op) {
  case OP_LT: return CC_L;
  case OP_GE: return CC_GE;
  case OP_GT: return CC_G;
  case OP_LE: return CC_LE;
  case OP_EQ: case OP_SEQ: return CC_E;
  default: return CC_NE;
  }
}

/* Binary operation by strategy (see gen_binop). */
static GEN void gen_binop_int(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  /* For a fused compare+branch: jump to target if the result is
   * `jump_when`. */
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  load_stack(j, RAX, ka);
  load_stack(j, RCX, kb);
  guard_int(j, RAX, ka);
  guard_int(j, RCX, kb);
  if (is_compare(op)) {
    int cc = compare_cc(op);
    ALU(j, ALU_CMP, 1, RAX, RCX);
    if (fused) {
      jump_to_pc_if(j, jump_when ? cc : cc ^ 1, branch_target);
      return;
    }
    set_bool(j, cc);
    store_stack(j, RAX, ka, AT_BOOL);
    return;
  }
  switch (op) {
  case OP_ADD: ALU(j, ALU_ADD, 0, RAX, RCX); deopt_if(j, CC_O); break;
  case OP_SUB: ALU(j, ALU_SUB, 0, RAX, RCX); deopt_if(j, CC_O); break;
  case OP_MUL: {
    MOV(j, RDX, RAX);
    IMUL(j, 0, RDX, RCX);
    deopt_if(j, CC_O);
    TEST(j, 0, RDX, RDX);
    int nonzero = branch_fwd(j, CC_NE); /* 0 * negative = -0 */
    MOV(j, T0, RAX);
    ALU(j, ALU_OR, 0, T0, RCX);
    deopt_if(j, CC_S);
    patch_here(j, nonzero);
    MOV(j, RAX, RDX);
    break;
  }
  case OP_DIV: {
    TEST(j, 1, RCX, RCX);
    deopt_if(j, CC_E);
    TEST(j, 1, RAX, RAX);
    int nonzero = branch_fwd(j, CC_NE); /* 0 / negative = -0 */
    TEST(j, 1, RCX, RCX);
    deopt_if(j, CC_S);
    patch_here(j, nonzero);
    /* 64-bit division of sign-extended int32s: cannot overflow */
    CQO(j);
    IDIV(j, 1, RCX);
    TEST(j, 1, RDX, RDX);
    deopt_if(j, CC_NE); /* not exact */
    MOVSXD(j, T0, RAX);
    ALU(j, ALU_CMP, 1, T0, RAX);
    deopt_if(j, CC_NE); /* INT_MIN / -1 */
    break;
  }
  case OP_MOD: {
    TEST(j, 1, RCX, RCX);
    deopt_if(j, CC_E);
    MOV(j, T0, RAX);
    CQO(j);
    IDIV(j, 1, RCX);
    TEST(j, 1, RDX, RDX);
    int nonzero = branch_fwd(j, CC_NE); /* -4 % 2 = -0 */
    TEST(j, 1, T0, T0);
    deopt_if(j, CC_S);
    patch_here(j, nonzero);
    MOV(j, RAX, RDX);
    break;
  }
  case OP_BAND: ALU(j, ALU_AND, 0, RAX, RCX); break;
  case OP_BOR: ALU(j, ALU_OR, 0, RAX, RCX); break;
  case OP_BXOR: ALU(j, ALU_XOR, 0, RAX, RCX); break;
  /* 32-bit shifts mask the count to 5 bits, as JS does */
  case OP_SHL: SHIFT_CL(j, SH_SHL, 0, RAX); break;
  case OP_SHR: SHIFT_CL(j, SH_SAR, 0, RAX); break;
  case OP_USHR:
    SHIFT_CL(j, SH_SHR, 0, RAX);
    TEST(j, 0, RAX, RAX);
    deopt_if(j, CC_S); /* result >= 2^31 isn't an int32 */
    break;
  }
  box_int(j, RAX);
  store_stack(j, RAX, ka, AT_INT);
}

static GEN void gen_binop_double(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  load_double(j, XMM0, ka);
  load_double(j, XMM1, kb);
  switch (op) {
  case OP_ADD: ADDSD(j, XMM0, XMM1); break;
  case OP_SUB: SUBSD(j, XMM0, XMM1); break;
  case OP_MUL: MULSD(j, XMM0, XMM1); break;
  case OP_DIV: DIVSD(j, XMM0, XMM1); break;
  default: {
    bool negate = op == OP_NE || op == OP_SNE;
    /* Unordered sets CF, ZF and PF: "above"/"above or equal" are false
     * then, and equality must also check "not parity". */
    switch (op) {
    case OP_LT: UCOMISD(j, XMM1, XMM0); SETCC(j, CC_A, RAX); break;
    case OP_GT: UCOMISD(j, XMM0, XMM1); SETCC(j, CC_A, RAX); break;
    case OP_LE: UCOMISD(j, XMM1, XMM0); SETCC(j, CC_AE, RAX); break;
    case OP_GE: UCOMISD(j, XMM0, XMM1); SETCC(j, CC_AE, RAX); break;
    default:
      UCOMISD(j, XMM0, XMM1);
      SETCC(j, CC_E, RAX);
      SETCC(j, CC_NP, RCX);
      ALU(j, ALU_AND, 0, RAX, RCX);
      break;
    }
    MOVZX8(j, RAX, RAX);
    if (fused) {
      bool jump_if_set = jump_when != negate;
      TEST(j, 0, RAX, RAX);
      jump_to_pc_if(j, jump_if_set ? CC_NE : CC_E, branch_target);
      return;
    }
    if (negate) ALUI(j, ALU_XOR, 0, RAX, 1);
    box_bool(j, RAX);
    store_stack(j, RAX, ka, AT_BOOL);
    return;
  }
  }
  MOVQ_RX(j, RAX, XMM0);
  canon_nan(j, RAX);
  store_stack(j, RAX, ka, AT_DOUBLE);
}

static GEN void gen_binop_generic(J *j, int op, int d, int branch_op, int branch_target) {
  int ka = d - 2, kb = d - 1;
  bool fused = branch_op >= 0;
  bool jump_when = branch_op == OP_JMP_IF_TRUE;
  LI(j, RDI, op);
  load_stack(j, RSI, ka);
  load_stack(j, RDX, kb);
  call_helper(j, H_BINOP);
  if (fused) {
    LI(j, T0, (int64_t)V_FALSE);
    ALU(j, ALU_CMP, 1, RAX, T0);
    jump_to_pc_if(j, jump_when ? CC_NE : CC_E, branch_target);
    return;
  }
  store_stack(j, RAX, ka, is_compare(op) ? AT_BOOL : AT_UNKNOWN);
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
  load_stack(j, RAX, k);
  guard_int(j, RAX, k);
  switch (op) {
  case OP_NEG:
    TEST(j, 0, RAX, RAX);
    deopt_if(j, CC_E); /* -0 */
    NEG(j, 0, RAX);
    deopt_if(j, CC_O); /* -INT_MIN */
    break;
  case OP_INC: case OP_DEC:
    ALUI(j, op == OP_INC ? ALU_ADD : ALU_SUB, 0, RAX, 1);
    deopt_if(j, CC_O);
    break;
  case OP_BNOT: NOT(j, 0, RAX); break;
  case OP_TONUM: break;
  case OP_NOT:
    TEST(j, 0, RAX, RAX);
    set_bool(j, CC_E);
    store_stack(j, RAX, k, AT_BOOL);
    return;
  }
  box_int(j, RAX);
  store_stack(j, RAX, k, AT_INT);
}

static GEN void gen_unop_bool(J *j, int d) { /* OP_NOT */
  int k = d - 1;
  load_stack(j, RAX, k);
  guard_bool(j, RAX, k);
  ALUI(j, ALU_XOR, 1, RAX, 1);
  store_stack(j, RAX, k, AT_BOOL);
}

static GEN void gen_unop_double(J *j, int op, int d) {
  int k = d - 1;
  if (op == OP_TONUM) {
    if (j->stype[k] == AT_INT || j->stype[k] == AT_DOUBLE) return;
    load_stack(j, RAX, k);
    tag_of(j, RAX);
    ALUI(j, ALU_CMP, 0, T0, TAG_INT);
    deopt_if(j, CC_A); /* tag > 0xFFF9: not a number */
    return;
  }
  load_double(j, XMM0, k);
  if (op == OP_NEG) {
    MOVQ_RX(j, RAX, XMM0);
    BTC(j, RAX, 63);
  } else {
    LI(j, T0, 1);
    CVTSI2SD32(j, XMM1, T0);
    if (op == OP_INC) ADDSD(j, XMM0, XMM1);
    else SUBSD(j, XMM0, XMM1);
    MOVQ_RX(j, RAX, XMM0);
  }
  canon_nan(j, RAX);
  store_stack(j, RAX, k, AT_DOUBLE);
}

static GEN void gen_unop_generic(J *j, int op, int d) {
  int k = d - 1;
  LI(j, RDI, op);
  load_stack(j, RSI, k);
  call_helper(j, H_UNOP);
  store_stack(j, RAX, k, op == OP_NOT ? AT_BOOL : AT_UNKNOWN);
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
  if (s == S_BOOL || j->stype[k] == AT_BOOL) {
    load_stack(j, RAX, k);
    guard_bool(j, RAX, k);
    /* RAX == V_FALSE means false */
    LI(j, T0, (int64_t)V_FALSE);
    ALU(j, ALU_CMP, 1, RAX, T0);
  } else if (s == S_INT) {
    load_stack(j, RAX, k);
    guard_int(j, RAX, k);
    TEST(j, 0, RAX, RAX);
  } else {
    load_stack(j, RDI, k);
    call_helper(j, H_TRUTHY);
    MOVZX8(j, RAX, RAX);
    TEST(j, 0, RAX, RAX);
  }
  jump_to_pc_if(j, jump_when ? CC_NE : CC_E, target);
}

/* Bounds-check the int32 index in RCX against the Array in RAX and leave
 * the address of the element in T0. (The fast paths of the array ops run
 * with pending slots, so they keep off the pool registers.) */
static void elem_addr(J *j) {
  LOAD32(j, T0, RAX, offsetof(Array, len));
  MOV32(j, RCX, RCX); /* zero-extend: negative indices become huge */
  ALU(j, ALU_CMP, 1, RCX, T0);
  deopt_if(j, CC_AE); /* bounds check */
  LOAD(j, T0, RAX, offsetof(Array, data));
  SHIFTI(j, SH_SHL, 1, RCX, 3);
  ALU(j, ALU_ADD, 1, T0, RCX);
}

static GEN void gen_get_elem(J *j, int pc, int d) {
  int ka = d - 2, ki = d - 1;
  if (strategy(j->fn, pc) != S_ARRAY) {
    load_stack(j, RDI, ka);
    load_stack(j, RSI, ki);
    call_helper(j, H_GET_ELEM);
    store_stack(j, RAX, ka, AT_UNKNOWN);
    return;
  }
  load_stack(j, RAX, ka);
  load_stack(j, RCX, ki);
  guard_array(j, RAX, ka);
  guard_int(j, RCX, ki);
  elem_addr(j);
  LOAD(j, RAX, T0, 0);
  store_stack(j, RAX, ka, AT_UNKNOWN);
}

static GEN void gen_set_elem(J *j, int pc, int d) {
  int ka = d - 3, ki = d - 2, kv = d - 1;
  int vtype = j->stype[kv];
  if (strategy(j->fn, pc) != S_ARRAY) {
    load_stack(j, RDI, ka);
    load_stack(j, RSI, ki);
    load_stack(j, RDX, kv);
    call_helper(j, H_SET_ELEM);
    store_stack(j, RAX, ka, vtype);
    return;
  }
  load_stack(j, RAX, ka);
  load_stack(j, RCX, ki);
  load_stack(j, RDX, kv);
  guard_array(j, RAX, ka);
  guard_int(j, RCX, ki);
  elem_addr(j);
  STORE(j, T0, 0, RDX);
  store_stack(j, RDX, ka, vtype);
}

/* The inline caches are data-driven: the code reads the IC (whose address is
 * a constant) and stays immutable; a miss calls the runtime, which updates it.
 * Branches to the miss path (`miss[0..n)`) are returned in `miss`. Leaves the
 * object pointer in T0 on the hit path. Clobbers T1 and RCX only, so the
 * helper's arguments (RDI, RSI, RDX) survive to the miss path. */
static GEN int gen_ic_check(J *j, int obj, int ic, int *miss) {
  int n = 0;
  tag_of(j, obj);
  ALUI(j, ALU_CMP, 0, T0, TAG_OBJ);
  miss[n++] = branch_fwd(j, CC_NE);
  MOV(j, T0, obj);
  SHIFTI(j, SH_SHL, 1, T0, 16);
  SHIFTI(j, SH_SHR, 1, T0, 16);
  LOAD32(j, T1, T0, offsetof(Object, h.type));
  ALUI(j, ALU_CMP, 0, T1, OBJ_OBJECT);
  miss[n++] = branch_fwd(j, CC_NE);
  LOAD(j, T1, T0, offsetof(Object, shape));
  LOAD(j, RCX, ic, offsetof(IC, shape));
  ALU(j, ALU_CMP, 1, T1, RCX);
  miss[n++] = branch_fwd(j, CC_NE);
  return n;
}

static GEN void gen_get_prop(J *j, int pc, int d) {
  int k = d - 1, miss[4];
  load_stack(j, RDI, k);
  LI(j, RSI, (int64_t)(uintptr_t)&j->fn->ics[read_u16(j->fn->code + pc + 1)]);
  int n = gen_ic_check(j, RDI, RSI, miss);
  LOAD(j, RCX, RSI, offsetof(IC, next));
  TEST(j, 1, RCX, RCX);
  miss[n++] = branch_fwd(j, CC_NE);
  LOAD32(j, RCX, RSI, offsetof(IC, slot));
  LOAD(j, T0, T0, offsetof(Object, slots));
  SHIFTI(j, SH_SHL, 1, RCX, 3);
  ALU(j, ALU_ADD, 1, T0, RCX);
  LOAD(j, RAX, T0, 0);
  int done = jump_fwd(j);
  for (int i = 0; i < n; i++) patch_here(j, miss[i]);
  call_helper(j, H_GET_PROP);
  patch_here(j, done);
  store_stack(j, RAX, k, AT_UNKNOWN);
}

static GEN void gen_set_prop(J *j, int pc, int d) {
  int ko = d - 2, kv = d - 1, miss[3];
  int vtype = j->stype[kv];
  load_stack(j, RDI, ko);
  LI(j, RSI, (int64_t)(uintptr_t)&j->fn->ics[read_u16(j->fn->code + pc + 1)]);
  load_stack(j, RDX, kv);
  int n = gen_ic_check(j, RDI, RSI, miss);
  LOAD32(j, RCX, RSI, offsetof(IC, slot));
  LOAD(j, T1, T0, offsetof(Object, slots));
  SHIFTI(j, SH_SHL, 1, RCX, 3);
  ALU(j, ALU_ADD, 1, T1, RCX);
  STORE(j, T1, 0, RDX);
  LOAD(j, RCX, RSI, offsetof(IC, next));
  TEST(j, 1, RCX, RCX);
  int same = branch_fwd(j, CC_E);
  STORE(j, T0, offsetof(Object, shape), RCX); /* a cached add */
  patch_here(j, same);
  MOV(j, RAX, RDX);
  int done = jump_fwd(j);
  for (int i = 0; i < n; i++) patch_here(j, miss[i]);
  call_helper(j, H_SET_PROP);
  patch_here(j, done);
  store_stack(j, RAX, ko, vtype);
}

static GEN void gen_obj_op(J *j, int pc, int d) {
  int op = j->fn->code[pc];
  if (op == OP_NEW_OBJECT) {
    call_helper(j, H_NEW_OBJECT);
    store_stack(j, RAX, d, AT_UNKNOWN);
  } else if (op == OP_GET_PROP) {
    gen_get_prop(j, pc, d);
  } else {
    gen_set_prop(j, pc, d);
  }
}

static GEN void gen_get_length(J *j, int pc, int d) {
  int k = d - 1;
  if (strategy(j->fn, pc) != S_ARRAY) {
    load_stack(j, RDI, k);
    call_helper(j, H_GET_LENGTH);
    store_stack(j, RAX, k, AT_UNKNOWN);
    return;
  }
  load_stack(j, RAX, k);
  guard_array(j, RAX, k);
  LOAD32(j, RAX, RAX, offsetof(Array, len));
  box_int(j, RAX);
  store_stack(j, RAX, k, AT_INT);
}

/* Prologue (entry point), deopt exit and epilogue. The entry is called as
 *   int entry(Frame *f, void *native_target)
 * and jumps straight to native_target, which is pc 0 for a normal call or
 * a loop header for OSR. */
static const int saved[] = {RBX, RBP, R12, R13, R14, R15};
static GEN void gen_prologue(J *j) {
  for (int i = 0; i < 6; i++) PUSH(j, saved[i]);
  /* return address + 6 pushes: realign rsp to 16 for helper calls */
  ALUI(j, ALU_SUB, 1, RSP, 8);
  MOV(j, R_FRAME, RDI);
  LOAD(j, R_SLOTS, RDI, offsetof(Frame, slots));
  fill_locals(j);
  JMP_R(j, RSI);

  /* deopt_exit: eax = bytecode pc, ecx = stack depth */
  j->deopt_exit = j->len;
  spill_locals(j);
  STORE32(j, R_FRAME, offsetof(Frame, pc), RAX);
  STORE32(j, R_FRAME, offsetof(Frame, sp), RCX);
  LI(j, RAX, 1);
  j->epilogue = j->len;
  ALUI(j, ALU_ADD, 1, RSP, 8);
  for (int i = 5; i >= 0; i--) POP(j, saved[i]);
  RET(j);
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

/* There is no x86 disassembler: the code is printed as hex bytes, 16 per
 * line, grouped by bytecode instruction. */
static void dump(J *j, JitCode *jc) {
  Function *fn = j->fn;
  FILE *out = stderr;
  const uint8_t *code = jc->mem;
  fprintf(out, "== x86-64 code for %s (%d bytes, %d guards) ==\n", fn->name, j->len,
          j->nguards_total);
  int start = 0;
  for (int pc = 0; pc <= fn->code_len; pc++) {
    if (pc < fn->code_len && j->pc_map[pc] < 0) continue;
    int end = pc < fn->code_len ? j->pc_map[pc] : j->len;
    for (int i = start; i < end; i += 16) {
      fprintf(out, "    %4x: ", i);
      for (int b = i; b < end && b < i + 16; b++) fprintf(out, " %02x", code[b]);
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
    STORE(j, R_SLOTS, local_off(l), T0);
  }
  for (int k = 0; k < d - 1; k++)
    if (j->ssrc[k] == l) j->ssrc[k] = -1;
  j->ltype[l] = j->stype[d - 1];
}

static GEN void gen_get_global(J *j, int g, int d) {
  LOAD_ABS(j, T0, (uintptr_t)&vm_globals[g]);
  store_stack(j, T0, d, AT_UNKNOWN);
}

static GEN void gen_set_global(J *j, int g, int d) {
  load_stack(j, T0, d - 1);
  STORE_ABS(j, (uintptr_t)&vm_globals[g], T0);
}

static GEN void gen_call(J *j, int argc, int d) {
  int k = d - 1 - argc;
  MOV(j, RDI, R_FRAME);
  LI(j, RSI, j->fn->nlocals + k);
  LI(j, RDX, argc);
  call_helper(j, H_CALL);
  store_stack(j, RAX, k, AT_UNKNOWN);
}

static GEN void gen_return(J *j, int d) {
  load_stack(j, RAX, d - 1);
  STORE(j, R_FRAME, offsetof(Frame, ret), RAX);
  ALU(j, ALU_XOR, 0, RAX, RAX);
  jump_back(j, j->epilogue);
}

static GEN void gen_new_array(J *j, int n, int d) {
  int k = d - n;
  LEA(j, RDI, R_SLOTS, stack_off(j, k));
  LI(j, RSI, n);
  call_helper(j, H_NEW_ARRAY);
  store_stack(j, RAX, k, AT_UNKNOWN);
}

/* The code of the instruction op at pc (operand stack depth d). Returns the
 * size of a conditional jump fused into it (or 0). */
static GEN int gen_insn(J *j, int pc, int op, int d) {
  Function *fn = j->fn;
  int next = pc + op_size(op);
  const uint8_t *arg = fn->code + pc + 1;
  if (collects_feedback(op) && !fn->feedback[pc]) {
    /* Never executed by the interpreter: deoptimize if we ever get here
     * ("soft deopt", see ../jit.c). */
    deopt_if(j, CC_ALWAYS);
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
  case OP_JMP: jump_to_pc_if(j, CC_ALWAYS, read_u16(arg)); break;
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

/* Deopt stub shared by the guards of the instruction at guard_pc:
 *   jmp over; stub: (materialize pending slots); eax = pc; ecx = depth;
 *   jmp deopt_exit; over: */
static GEN void gen_stub(J *j, int guard_pc) {
  if (!j->nguards) return;
  int over = jump_fwd(j);
  for (int i = 0; i < j->nguards; i++) patch_here(j, j->guards[i]);
  int c = j->fn->depth[guard_pc] - j->spb;
  if (c > NPOOL) c = NPOOL;
  for (int i = 0; i < c; i++) materialize(j, j->spb + i, j->spk[i], j->spa[i]);
  LI(j, RAX, guard_pc);
  LI(j, RCX, j->fn->depth[guard_pc]);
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
static GEN JitCode *install_code(J *j) {
  JitCode *jc = NULL;
  size_t size = ((size_t)j->len + 4095) & ~(size_t)4095;
  void *mem = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (mem != MAP_FAILED) {
    memcpy(mem, j->buf, j->len);
    /* W^X: make it executable only after writing it. x86 keeps the
     * instruction cache coherent, so no flush is needed. */
    if (mprotect(mem, size, PROT_READ | PROT_EXEC) != 0) {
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
    for (int pc = 0; pc < j->fn->code_len; pc++) jc->pc_map[pc] = j->pc_map[pc];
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
      fprintf(stderr, "[jit] compiled %s: %d bytecode bytes -> %d x86-64 bytes, %d guards\n",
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
