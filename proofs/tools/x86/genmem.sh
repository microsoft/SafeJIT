#!/usr/bin/env bash
# Regenerate the genmem.py bridge files. Lemmas with an indexed SIB operand
# take four walks each (one per scale), and Lean checks a file's lemmas one
# after another, so those are spread over small files.
set -e
cd "$(dirname "$0")/../../.."
G="python3 proofs/tools/x86/genmem.py"
O=proofs/SafeJIT/X86
$G '`mov` loads from `[base + disp]`.' load:rexw:m0 load:rexw:d8 load:rexw:d32 load:rex:m0 load:rex:d8 load:rex:d32 load:none:m0 load:none:d8 load:none:d32 > $O/BridgeMemLoad.lean
$G '`mov` stores to `[base + disp]`.' store:rexw:m0 store:rexw:d8 store:rexw:d32 store:rex:m0 store:rex:d8 store:rex:d32 store:none:m0 store:none:d8 store:none:d32 > $O/BridgeMemStore.lean
$G '`lea` and `movsxd` with `[base + disp]` operands.' lea:rexw:m0 lea:rexw:d8 lea:rexw:d32 movsxd:rexw:m0 movsxd:rexw:d8 movsxd:rexw:d32 > $O/BridgeMemLea.lean
$G '`mov`, `lea` and `movsxd` with SIB operands without an index (e.g. `[rsp + disp]`).' load:rexw:sn0 load:rexw:sn8 load:rexw:sn32 load:none:sn8 load:none:sn32 store:rexw:sn0 store:rexw:sn8 store:rexw:sn32 store:none:sn8 store:none:sn32 lea:rexw:sn8 lea:rexw:sn32 movsxd:rexw:sn8 > $O/BridgeMemSibN.lean
$G 'Absolute `mov` loads and stores `[disp32]` (SIB without base and index).' load:rexw:sabs store:rexw:sabs > $O/BridgeMemAbs.lean
SX='with indexed SIB operands `[base + index << scale + disp]`.'
$G "\`mov\` loads $SX" load:rexw:sx0 load:rexw:sx8 > $O/BridgeMemSibX1.lean
$G "\`mov\` loads $SX" load:rex:sx0 load:none:sx0 > $O/BridgeMemSibX2.lean
$G "\`mov\` loads and \`lea\` $SX" load:none:sx8 lea:rexw:sx0 > $O/BridgeMemSibX3.lean
$G "\`lea\` and \`movsxd\` $SX" lea:rexw:sx8 movsxd:rexw:sx0 > $O/BridgeMemSibX4.lean
$G "\`mov\` stores $SX" store:rexw:sx0 store:rexw:sx8 > $O/BridgeMemSibX5.lean
$G "\`mov\` stores $SX" store:rex:sx0 store:none:sx0 store:none:sx8 > $O/BridgeMemSibX6.lean
$G 'RIP-relative `mov` loads `[rip + disp32]`.' load:rexw:rip load:rex:rip load:none:rip movzb:none:rip > $O/BridgeMemRip1.lean
$G 'RIP-relative `mov` stores and `lea` `[rip + disp32]`.' store:rexw:rip store:rex:rip store:none:rip lea:rexw:rip > $O/BridgeMemRip2.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), `[base + disp]`.' sti8:none:m0 sti8:none:d8 sti8:none:d32 sti8:rex:d8 > $O/BridgeMemImm1.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), `[base + disp]`.' sti32:none:m0 sti32:none:d8 sti32:none:d32 sti32:rex:m0 > $O/BridgeMemImm2.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), `[base + disp]` and `[rip + disp32]`.' sti32:rexw:m0 sti32:rexw:d8 sti8:none:rip sti32:none:rip > $O/BridgeMemImm3.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), SIB without index.' sti8:none:sn8 sti8:none:sn32 sti8:rex:sn8 sti32:none:sn8 > $O/BridgeMemImm4.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), SIB without index.' sti32:none:sn32 sti32:rexw:sn8 sti32:rexw:sn32 > $O/BridgeMemImm5.lean
$G "\`mov\` of an immediate to memory (\`C6\`/\`C7\`), $SX" sti8:none:sx0 sti8:rex:sx0 > $O/BridgeMemImmX1.lean
$G "\`mov\` of an immediate to memory (\`C6\`/\`C7\`), $SX" sti32:none:sx0 sti32:rex:sx0 > $O/BridgeMemImmX2.lean
$G "\`mov\` of an immediate to memory (\`C6\`/\`C7\`), $SX" sti8:none:sx8 > $O/BridgeMemImmX3.lean
$G 'Register-form `mov r32, r32` (`89`, ± REX) and `movsxd r64, r32` (`REX.W 63`).' store:none:rr store:rex:rr movsxd:rexw:rr > $O/BridgeMovRR.lean
$G '`movzx` byte/word loads.' movzb:none:m0 movzb:none:d8 movzb:none:d32 movzb:none:sn8 movzb:rex:m0 movzb:rex:d8 movzw:none:m0 movzw:none:d8 > $O/BridgeMovzx.lean
$G "\`movzx\` byte loads $SX" movzb:none:sx0 movzb:rex:sx0 > $O/BridgeMovzxSib.lean
$G "\`movzx\` word loads $SX" movzw:none:sx8 movzw:rex:sx8 > $O/BridgeMovzxSib2.lean
$G '`movsx` byte/word loads and register forms (`0F BE`/`0F BF`).' movsb:none:m0 movsb:rex:sn0 movsb:none:rr movsb:rexw:rr movsw:rexw:rr > $O/BridgeMovsx.lean
$G "\`movsx\` word loads $SX" movsw:rex:sx0 movsw:rexw:sx0 > $O/BridgeMovsxSib.lean
$G "\`movsx\` word loads $SX" movsw:none:sx0 > $O/BridgeMovsxSib2.lean
$G 'Multi-byte `nop`s (`0F 1F /0`), as emitted for alignment padding.' nop:none:m0 nop:none:d8 nop:none:d32 > $O/BridgeNop.lean
$G "Multi-byte \`nop\`s $SX" nop:none:sx8 nop:p66:sx8 > $O/BridgeNopSib1.lean
$G "Multi-byte \`nop\`s $SX" nop:none:sx32 nop:p66:sx32 > $O/BridgeNopSib2.lean
$G "Multi-byte \`nop\`s $SX" nop:p6666:sx32 > $O/BridgeNopSib3.lean
$G "Multi-byte \`nop\`s $SX" nop:p662e:sx32 > $O/BridgeNopSib4.lean
$G "Multi-byte \`nop\`s $SX" nop:p66662e:sx32 > $O/BridgeNopSib5.lean
A='ALU instructions with a memory operand'
$G "$A: \`ALU r, r/m\`." rm.cmp:none:m0 rm.cmp:none:d8 rm.cmp:none:d32 rm.cmp:none:rip > $O/BridgeMemAlu1.lean
$G "$A: \`ALU r, r/m\`." rm.cmp:rex:d8 rm.cmp:rexw:d8 rm.add:none:d8 rm.add:rex:d8 > $O/BridgeMemAlu2.lean
$G "$A: \`ALU r/m, r\`." mr.cmp:none:d8 mr.cmp:rex:d8 mr.cmp:rexw:m0 mr.add:none:d8 > $O/BridgeMemAlu3.lean
$G "$A: \`ALU r/m, imm8\` (\`83\`)." mi8.add:none:d8 mi8.add:none:d32 mi8.sub:none:d8 mi8.sub:none:d32 > $O/BridgeMemAlu4.lean
$G "$A: \`ALU r/m, imm8\` (\`83\`)." mi8.cmp:none:m0 mi8.cmp:none:d8 mi8.cmp:none:d32 mi8.sub:rex:d32 > $O/BridgeMemAlu5.lean
$G "$A: \`ALU r/m, imm8\` (\`83\`)." mi8.cmp:rex:d8 mi8.cmp:rexw:m0 mi8.sub:none:rip mi8.add:rexw:d8 > $O/BridgeMemAlu6.lean
$G "$A: \`ALU r/m8, imm8\` (\`80\`)." bi.cmp:none:m0 bi.cmp:none:d8 bi.cmp:none:d32 bi.cmp:none:rip > $O/BridgeMemAlu7.lean
$G "$A: \`ALU r/m8, imm8\` (\`80\`)." bi.cmp:rex:d8 bi.or:none:m0 > $O/BridgeMemAlu8.lean
$G "$A, SIB without index." mi8.cmp:none:sn8 mi8.add:none:sn32 rm.add:rexw:sn8 > $O/BridgeMemAluSib1.lean
$G "$A, SIB without index." bi.cmp:none:sn0 mr.cmp:none:sn32 rm.cmp:rex:sn8 > $O/BridgeMemAluSib2.lean
$G "$A $SX" bi.cmp:none:sx0 > $O/BridgeMemAluX1.lean
$G "$A $SX" mi8.cmp:none:sx8 > $O/BridgeMemAluX2.lean
$G "$A $SX" rm.add:rexw:sx8 > $O/BridgeMemAluX3.lean
$G "$A $SX" bi.cmp:rex:sx0 > $O/BridgeMemAluX4.lean
D='with base-less SIB operands `[index << scale + disp32]`.'
$G "\`mov\` loads $D" load:rexw:sxd load:rex:sxd > $O/BridgeMemSxd1.lean
$G "\`mov\` loads and stores $D" load:none:sxd store:rexw:sxd > $O/BridgeMemSxd2.lean
$G "\`lea\` and \`movsxd\` $D" lea:rexw:sxd movsxd:rexw:sxd > $O/BridgeMemSxd3.lean
$G "32-bit \`lea\` $D" lea:rex:sxd lea:none:sxd > $O/BridgeMemSxd4.lean
$G "Indirect near \`jmp\` (\`FF /4\`): register and jump-table operands." jmpi:none:rr jmpi:none:sxd > $O/BridgeJmpInd.lean
$G "Indirect near \`jmp\` (\`FF /4\`) through a jump table indexed by \`r8\`–\`r15\` (\`REX.X\`)." jmpi:rex:sxd > $O/BridgeJmpIndRex.lean
L='32-bit `lea` (zero-extending the truncated address)'
$G "$L, \`[base + disp]\`." lea:none:m0 lea:none:d8 lea:none:d32 lea:rex:d8 > $O/BridgeMemLea32.lean
$G "$L, SIB without index." lea:none:sn8 > $O/BridgeMemLea32Sib.lean
$G "$L $SX" lea:none:sx0 lea:rex:sx0 > $O/BridgeMemLea32X1.lean
$G "$L $SX" lea:none:sx8 > $O/BridgeMemLea32X2.lean
$G "$L $SX" lea:rex:sx8 > $O/BridgeMemLea32X3.lean
$G "$L $SX" lea:rex:sx32 > $O/BridgeMemLea32X4.lean
S="python3 proofs/tools/x86/genshift.py"
for op in shl shr sar; do
  M=$(echo ${op^})
  $S "Shifts: \`$op r, imm8\` (\`C1\`), register operand." $op:imm:none $op:imm:rex $op:imm:rexw > $O/BridgeShift${M}Imm.lean
  $S "Shifts: \`$op r, cl\` (\`D3\`), register operand." $op:cl:none $op:cl:rex $op:cl:rexw > $O/BridgeShift${M}Cl.lean
done
S="python3 proofs/tools/x86/gengrp3.py"
$S "Group 3 (\`F7\`), register operand: \`neg\`." neg:none neg:rex neg:rexw > $O/BridgeNeg.lean
$S "Group 3 (\`F7\`), register operand: \`not\`." not:none not:rex not:rexw > $O/BridgeNot.lean
$S "8-bit \`test\` (\`84 /r\`, \`F6 /0 ib\`), register operands." test8:none test8:rex testi8:none testi8h:none > $O/BridgeTest8.lean
python3 proofs/tools/x86/gencc.py setcc:none setcc:rex cmov:none cmov:rex cmov:rexw > $O/BridgeCc.lean
python3 proofs/tools/x86/genmul.py imul:none imul:rex imul:rexw imul8:rexw imul32:rexw cltq:rexw cqto:rexw movi:rexw > $O/BridgeMul.lean

# Coverage additions (see proofs/tools/x86/coverage.py).
G="python3 proofs/tools/x86/genmem.py"
SX='with indexed SIB operands `[base + index << scale + disp]`.'
$G '`mov` loads/stores with REX and SIB without index (e.g. `[r12 + disp]`, `[rsp + disp]` with `r8`-`r15`).' load:rex:sn0 load:rex:sn8 load:rex:sn32 load:none:sn0 > $O/BridgeMemSibR1.lean
$G '`mov` loads/stores with REX and SIB without index (e.g. `[r12 + disp]`, `[rsp + disp]` with `r8`-`r15`).' store:rex:sn0 store:rex:sn8 store:rex:sn32 store:none:sn0 > $O/BridgeMemSibR2.lean
$G '`lea`, `movsxd` and `movzx` with SIB operands without an index.' lea:rex:sn8 lea:rex:sn32 lea:rex:d32 movsxd:rexw:sn0 movsxd:rexw:sn32 > $O/BridgeMemSibR3.lean
$G '`movzx` loads with REX or SIB operands.' movzb:none:sn32 movzb:rex:sn8 movzw:rex:m0 > $O/BridgeMemSibR4.lean
$G "\`mov\` loads $SX" load:rex:sx8 > $O/BridgeMemSibX7.lean
$G "\`mov\` stores $SX" store:rex:sx8 store:rex:sx32 > $O/BridgeMemSibX8.lean
$G "\`mov\` stores and \`lea\` $SX" store:none:sx32 lea:rexw:sx32 > $O/BridgeMemSibX9.lean
$G "\`movzx\` byte loads $SX" movzb:none:sx8 movzb:rex:sx8 > $O/BridgeMovzxSib3.lean
$G '`mov` of an immediate to memory (`C6`/`C7`), various modes.' sti32:rexw:rip sti32:rexw:d32 sti32:rexw:sn0 sti32:none:sn0 sti32:rex:d8 > $O/BridgeMemImm6.lean
$G "\`mov\` of an immediate to memory (\`C6\`/\`C7\`), $SX" sti8:rex:sx8 sti32:none:sx8 > $O/BridgeMemImmX4.lean
$G "\`mov\` of an immediate to memory (\`C6\`/\`C7\`), $SX" sti32:rexw:sx0 sti32:rexw:sx8 > $O/BridgeMemImmX5.lean
$G 'ALU with a memory operand (`[base + disp]`, SIB without index, `[rip + disp32]`).' mi8.cmp:none:sn32 rm.cmp:none:sn8 rm.add:rexw:d8 mi8.or:rexw:sn0 mi8.add:rexw:sn0 > $O/BridgeMemAlu9.lean
$G 'ALU with a memory operand (`[base + disp]`, SIB without index, `[rip + disp32]`).' rm.cmp:rexw:rip mi8.add:rexw:rip mr.cmp:rexw:rip rm.cmp:rex:sn32 rm.sub:rex:d8 > $O/BridgeMemAlu10.lean
$G 'ALU with a memory operand (`[base + disp]`, SIB without index, `[rip + disp32]`).' rm.cmp:rexw:m0 mi8.cmp:rexw:d8 mr.add:rex:sn0 mr.cmp:rex:m0 mr.cmp:rexw:sn8 > $O/BridgeMemAlu11.lean
$G 'ALU with a memory operand (`[base + disp]`, SIB without index, `[rip + disp32]`).' mr.cmp:rex:sn8 mr.and:rex:d8 bi.add:none:d32 > $O/BridgeMemAlu12.lean
$G "ALU with a memory operand $SX" bi.or:none:sx0 bi.cmp:none:sx8 > $O/BridgeMemAluSib3.lean
$G "ALU with a memory operand $SX" bi.cmp:rex:sx8 rm.cmp:rexw:sx0 > $O/BridgeMemAluSib4.lean
$G "ALU with a memory operand $SX" mr.cmp:none:sx0 > $O/BridgeMemAluSib5.lean
$G "ALU with a memory operand, SIB without index." bi.cmp:none:sn32 > $O/BridgeMemAluSib6.lean
$G "ALU with a memory operand, SIB without index." mr.cmp:none:sn0 > $O/BridgeMemAluSib7.lean
A="python3 proofs/tools/x86/genalu.py"
$G 'Byte stores (`88 /r`) to `[base + disp]` and SIB without index.' store8:none:m0 store8:none:d8 store8:none:d32 store8:none:sn8 store8:rex:m0 store8:rex:d8 store8:rex:sn0 store8:rex:sn8 > $O/BridgeMemByte1.lean
$G "Byte stores (\`88 /r\`) $SX" store8:none:sx0 store8:rex:sx0 > $O/BridgeMemByteX1.lean
$G "Byte stores (\`88 /r\`) $SX" store8:none:sx8 store8:rex:sx8 > $O/BridgeMemByteX2.lean
$G "Byte stores (\`88 /r\`) $SX" store8h:none:sx8 > $O/BridgeMemByteX3.lean
$G "Byte ALU \`op r/m8, r8\` (\`00\`..\`38 /r\`) $SX" mr8.or:none:sx0 mr8.cmp:none:sx0 > $O/BridgeMemByteX4.lean
$G 'Word stores (`66 89 /r`), SIB without index.' store16:p66:sn8 store16:p66.rex:sn0 store16:p66.rex:sn8 > $O/BridgeMemWord1.lean
$G "Word stores (\`66 89 /r\`) $SX" store16:p66:sx0 store16:p66:sx8 > $O/BridgeMemWordX1.lean
$G "Word stores (\`66 89 /r\`) $SX" store16:p66.rex:sx0 store16:p66.rex:sx8 > $O/BridgeMemWordX2.lean
$A 'Group-1 ALU with an immediate on a byte register (`80 /n ib`), and the accumulator short forms (`3C`, `3D`, `05`).' cmp:none:80 cmp:rex:80 or:rex:80 cmp:none:3c cmp:none:3d cmp:rexw:3d add:rexw:05 > $O/BridgeAluImmByte.lean
$A 'Group-1 ALU with an immediate on a register (`81`/`83`), further prefix variants.' cmp:rex:81 and:rex:81 or:none:81 or:rex:83 xor:none:83 > $O/BridgeAluImmRex.lean
G="python3 proofs/tools/x86/genmem.py"
$G '`movzx` with a register source.' movzb:none:rr movzbh:none:rr movzb:rex:rr movzw:none:rr movzw:rex:rr > $O/BridgeMovzxRR.lean
S="python3 proofs/tools/x86/gengrp3.py"
$S "Byte \`cmp\` (\`38 /r\`) and further \`test\` immediates (\`F6 /0 ib\` with REX, \`F7 /0 id\`), register operands." cmp8:none cmp8:rex testi8:rex testi32:none > $O/BridgeCmp8.lean
S="python3 proofs/tools/x86/genshift.py"
$S "Shift by one (\`D1 /n\`), register operand." shr:one:none shr:one:rexw > $O/BridgeShift1.lean
# group VSARITH (gen_stub's materialize loop)
$G "\`mov\` loads $SX" load:rexw:sx32 > $O/BridgeVsArithSx32a.lean
$G "\`movzx\` byte loads $SX" movzb:rex:sx32 > $O/BridgeVsArithSx32b.lean
$G 'ALU with a memory operand (`[base + disp32]`, REX).' rm.cmp:rex:d32 > $O/BridgeMemAluVsb.lean
# group VSTOP (gen_step's snapshot loop)
$G "Byte stores (\`88 /r\`) $SX" store8:rex:sx32 > $O/BridgeVsTop1.lean
$G "\`mov\` stores $SX" store:rexw:sx32 > $O/BridgeVsTop2.lean
$G 'ALU with a memory operand (`[base + disp32]`, REX.W).' rm.add:rexw:d32 > $O/BridgeVsTop3.lean
