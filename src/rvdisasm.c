/* A small RV64IMD disassembler, enough to read what the JIT emits. */
#include "js.h"

#include <inttypes.h>

static const char *xr[32] = {"zero", "ra", "sp", "gp", "tp", "t0", "t1", "t2", "s0", "s1", "a0",
                             "a1",   "a2", "a3", "a4", "a5", "a6", "a7", "s2", "s3", "s4", "s5",
                             "s6",   "s7", "s8", "s9", "s10", "s11", "t3", "t4", "t5", "t6"};
static const char *fr[32] = {"ft0", "ft1", "ft2",  "ft3",  "ft4", "ft5", "ft6",  "ft7",
                             "fs0", "fs1", "fa0",  "fa1",  "fa2", "fa3", "fa4",  "fa5",
                             "fa6", "fa7", "fs2",  "fs3",  "fs4", "fs5", "fs6",  "fs7",
                             "fs8", "fs9", "fs10", "fs11", "ft8", "ft9", "ft10", "ft11"};

void rv_disasm(FILE *o, uint32_t w, uint64_t addr) {
  int opc = w & 0x7f, rd = (w >> 7) & 31, f3 = (w >> 12) & 7, rs1 = (w >> 15) & 31,
      rs2 = (w >> 20) & 31, f7 = w >> 25;
  int32_t immi = (int32_t)w >> 20;
  int32_t imms = (((int32_t)w >> 25) << 5) | ((w >> 7) & 31);
  int32_t immb = ((int32_t)(w & 0x80000000) >> 19) | ((w & 0x80) << 4) | ((w >> 20) & 0x7e0) |
                 ((w >> 7) & 0x1e);
  int32_t immj = ((int32_t)(w & 0x80000000) >> 11) | (w & 0xff000) | ((w >> 9) & 0x800) |
                 ((w >> 20) & 0x7fe);
  static const char *alu[8] = {"add", "sll", "slt", "sltu", "xor", "srl", "or", "and"};
  static const char *mext[8] = {"mul", "mulh", "mulhsu", "mulhu", "div", "divu", "rem", "remu"};
  switch (opc) {
  case 0x37: fprintf(o, "lui     %s, 0x%x", xr[rd], w >> 12); return;
  case 0x17: fprintf(o, "auipc   %s, 0x%x", xr[rd], w >> 12); return;
  case 0x6f:
    if (rd == 0) fprintf(o, "j       %" PRIx64, addr + immj);
    else fprintf(o, "jal     %s, %" PRIx64, xr[rd], addr + immj);
    return;
  case 0x67:
    if (rd == 0 && rs1 == 1 && immi == 0) fprintf(o, "ret");
    else if (rd == 0) fprintf(o, "jr      %d(%s)", immi, xr[rs1]);
    else fprintf(o, "jalr    %s, %d(%s)", xr[rd], immi, xr[rs1]);
    return;
  case 0x63: {
    static const char *b[8] = {"beq", "bne", "?", "?", "blt", "bge", "bltu", "bgeu"};
    if (rs2 == 0 && (f3 == 0 || f3 == 1))
      fprintf(o, "%sz    %s, %" PRIx64, b[f3], xr[rs1], addr + immb);
    else
      fprintf(o, "%-7s %s, %s, %" PRIx64, b[f3], xr[rs1], xr[rs2], addr + immb);
    return;
  }
  case 0x03: {
    static const char *l[8] = {"lb", "lh", "lw", "ld", "lbu", "lhu", "lwu", "?"};
    fprintf(o, "%-7s %s, %d(%s)", l[f3], xr[rd], immi, xr[rs1]);
    return;
  }
  case 0x23: {
    static const char *s[8] = {"sb", "sh", "sw", "sd", "?", "?", "?", "?"};
    fprintf(o, "%-7s %s, %d(%s)", s[f3], xr[rs2], imms, xr[rs1]);
    return;
  }
  case 0x13:
    if (f3 == 0 && rs1 == 0) fprintf(o, "li      %s, %d", xr[rd], immi);
    else if (f3 == 0 && immi == 0) fprintf(o, "mv      %s, %s", xr[rd], xr[rs1]);
    else if (f3 == 1) fprintf(o, "slli    %s, %s, %d", xr[rd], xr[rs1], immi & 63);
    else if (f3 == 5) fprintf(o, "%s    %s, %s, %d", (immi & 0x400) ? "srai" : "srli", xr[rd], xr[rs1], immi & 63);
    else if (f3 == 3 && immi == 1) fprintf(o, "seqz    %s, %s", xr[rd], xr[rs1]);
    else if (f3 == 4 && immi == -1) fprintf(o, "not     %s, %s", xr[rd], xr[rs1]);
    else fprintf(o, "%-7s %s, %s, %d", f3 == 0 ? "addi" : f3 == 2 ? "slti" : f3 == 3 ? "sltiu" : f3 == 4 ? "xori" : f3 == 6 ? "ori" : "andi", xr[rd], xr[rs1], immi);
    return;
  case 0x1b:
    if (f3 == 0 && immi == 0) fprintf(o, "sext.w  %s, %s", xr[rd], xr[rs1]);
    else if (f3 == 0) fprintf(o, "addiw   %s, %s, %d", xr[rd], xr[rs1], immi);
    else fprintf(o, "%-7s %s, %s, %d", f3 == 1 ? "slliw" : (immi & 0x400) ? "sraiw" : "srliw", xr[rd], xr[rs1], immi & 31);
    return;
  case 0x33: {
    char name[16];
    if (f7 == 1) snprintf(name, sizeof name, "%s", mext[f3]);
    else if (f7 == 0x20) snprintf(name, sizeof name, "%s", f3 == 0 ? "sub" : "sra");
    else snprintf(name, sizeof name, "%s", alu[f3]);
    if (f7 == 0 && f3 == 3 && rs1 == 0) fprintf(o, "snez    %s, %s", xr[rd], xr[rs2]);
    else if (f7 == 0x20 && f3 == 0 && rs1 == 0) fprintf(o, "neg     %s, %s", xr[rd], xr[rs2]);
    else fprintf(o, "%-7s %s, %s, %s", name, xr[rd], xr[rs1], xr[rs2]);
    return;
  }
  case 0x3b: {
    char name[16];
    if (f7 == 1) snprintf(name, sizeof name, "%sw", mext[f3]);
    else if (f7 == 0x20) snprintf(name, sizeof name, "%s", f3 == 0 ? "subw" : "sraw");
    else snprintf(name, sizeof name, "%sw", alu[f3]);
    fprintf(o, "%-7s %s, %s, %s", name, xr[rd], xr[rs1], xr[rs2]);
    return;
  }
  case 0x53:
    switch (f7) {
    case 0x01: fprintf(o, "fadd.d  %s, %s, %s", fr[rd], fr[rs1], fr[rs2]); return;
    case 0x05: fprintf(o, "fsub.d  %s, %s, %s", fr[rd], fr[rs1], fr[rs2]); return;
    case 0x09: fprintf(o, "fmul.d  %s, %s, %s", fr[rd], fr[rs1], fr[rs2]); return;
    case 0x0d: fprintf(o, "fdiv.d  %s, %s, %s", fr[rd], fr[rs1], fr[rs2]); return;
    case 0x11:
      if (f3 == 1 && rs1 == rs2) fprintf(o, "fneg.d  %s, %s", fr[rd], fr[rs1]);
      else fprintf(o, "%-7s %s, %s, %s", f3 == 0 ? "fsgnj.d" : f3 == 1 ? "fsgnjn.d" : "fsgnjx.d", fr[rd], fr[rs1], fr[rs2]);
      return;
    case 0x51:
      fprintf(o, "%-7s %s, %s, %s", f3 == 0 ? "fle.d" : f3 == 1 ? "flt.d" : "feq.d", xr[rd], fr[rs1], fr[rs2]);
      return;
    case 0x69: fprintf(o, "fcvt.d.w %s, %s", fr[rd], xr[rs1]); return;
    case 0x71: fprintf(o, "fmv.x.d %s, %s", xr[rd], fr[rs1]); return;
    case 0x79: fprintf(o, "fmv.d.x %s, %s", fr[rd], xr[rs1]); return;
    }
    break;
  }
  fprintf(o, ".word   0x%08x", w);
}
