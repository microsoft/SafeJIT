import JuicySteak.Proc.BridgeR.Sub
import JuicySteak.Proc.BridgeR.Sll
import JuicySteak.Proc.BridgeR.Slt
import JuicySteak.Proc.BridgeR.Sltu
import JuicySteak.Proc.BridgeR.Xor
import JuicySteak.Proc.BridgeR.Or
import JuicySteak.Proc.BridgeR.And
import JuicySteak.Proc.BridgeR.Srl
import JuicySteak.Proc.BridgeR.Sra
import JuicySteak.Proc.BridgeR.Addw
import JuicySteak.Proc.BridgeR.Subw
import JuicySteak.Proc.BridgeR.Sllw
import JuicySteak.Proc.BridgeR.Srlw
import JuicySteak.Proc.BridgeR.Sraw

/-!
# ISA bridge: register-register ALU instructions (OP and OP-32)

Each lemma runs one Sail `cycle` on the instruction word with symbolic register
indices and immediates, under `Cfg`, and gives the abstract effect on the register
file. Leaves are closed by `alu_leaf`.
-/
