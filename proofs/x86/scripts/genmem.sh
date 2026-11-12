#!/bin/sh
# Regenerate the genmem.py bridge files. Lemmas with an indexed SIB operand
# take four walks each (one per scale), and Lean checks a file's lemmas one
# after another, so those are spread over small files.
set -e
cd "$(dirname "$0")/.."
G="python3 scripts/genmem.py"
O=JuicySteakX86
$G '`mov` loads from `[base + disp]`.' load:rexw:m0 load:rexw:d8 load:rexw:d32 load:rex:m0 load:rex:d8 load:rex:d32 load:none:m0 load:none:d8 load:none:d32 > $O/BridgeMemLoad.lean
$G '`mov` stores to `[base + disp]`.' store:rexw:m0 store:rexw:d8 store:rexw:d32 store:rex:m0 store:rex:d8 store:rex:d32 store:none:m0 store:none:d8 store:none:d32 > $O/BridgeMemStore.lean
$G '`lea` and `movsxd` with `[base + disp]` operands.' lea:rexw:m0 lea:rexw:d8 lea:rexw:d32 movsxd:rexw:m0 movsxd:rexw:d8 movsxd:rexw:d32 > $O/BridgeMemLea.lean
$G '`mov`, `lea` and `movsxd` with SIB operands without an index (e.g. `[rsp + disp]`).' load:rexw:sn0 load:rexw:sn8 load:rexw:sn32 load:none:sn8 load:none:sn32 store:rexw:sn0 store:rexw:sn8 store:rexw:sn32 store:none:sn8 store:none:sn32 lea:rexw:sn8 lea:rexw:sn32 movsxd:rexw:sn8 > $O/BridgeMemSibN.lean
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
L='32-bit `lea` (zero-extending the truncated address)'
$G "$L, \`[base + disp]\`." lea:none:m0 lea:none:d8 lea:none:d32 lea:rex:d8 > $O/BridgeMemLea32.lean
$G "$L, SIB without index." lea:none:sn8 > $O/BridgeMemLea32Sib.lean
$G "$L $SX" lea:none:sx0 lea:rex:sx0 > $O/BridgeMemLea32X1.lean
$G "$L $SX" lea:none:sx8 > $O/BridgeMemLea32X2.lean
$G "$L $SX" lea:rex:sx8 > $O/BridgeMemLea32X3.lean
S="python3 scripts/genshift.py"
for op in shl shr sar; do
  M=$(echo ${op^})
  $S "Shifts: \`$op r, imm8\` (\`C1\`), register operand." $op:imm:none $op:imm:rex $op:imm:rexw > $O/BridgeShift${M}Imm.lean
  $S "Shifts: \`$op r, cl\` (\`D3\`), register operand." $op:cl:none $op:cl:rex $op:cl:rexw > $O/BridgeShift${M}Cl.lean
done
S="python3 scripts/gengrp3.py"
$S "Group 3 (\`F7\`), register operand: \`neg\`." neg:none neg:rex neg:rexw > $O/BridgeNeg.lean
$S "Group 3 (\`F7\`), register operand: \`not\`." not:none not:rex not:rexw > $O/BridgeNot.lean
$S "8-bit \`test\` (\`84 /r\`, \`F6 /0 ib\`), register operands." test8:none test8:rex testi8:none testi8h:none > $O/BridgeTest8.lean
python3 scripts/gencc.py setcc:none setcc:rex cmov:none cmov:rex cmov:rexw > $O/BridgeCc.lean
python3 scripts/genmul.py imul:none imul:rex imul:rexw imul8:rexw imul32:rexw cltq:rexw cqto:rexw movi:rexw > $O/BridgeMul.lean
