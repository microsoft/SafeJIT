import JuicySteak.Proc.BridgeI.Slti
import JuicySteak.Proc.BridgeI.Sltiu
import JuicySteak.Proc.BridgeI.Xori
import JuicySteak.Proc.BridgeI.Ori
import JuicySteak.Proc.BridgeI.Andi
import JuicySteak.Proc.BridgeI.Slli
import JuicySteak.Proc.BridgeI.Srli
import JuicySteak.Proc.BridgeI.Srai
import JuicySteak.Proc.BridgeI.Addiw
import JuicySteak.Proc.BridgeI.Slliw
import JuicySteak.Proc.BridgeI.Srliw
import JuicySteak.Proc.BridgeI.Sraiw
import JuicySteak.Proc.BridgeI.Lui
import JuicySteak.Proc.BridgeI.Auipc

/-!
# ISA bridge: immediate ALU instructions (OP-IMM, OP-IMM-32, LUI, AUIPC)

Each lemma runs one Sail `cycle` on the instruction word with symbolic register
indices and immediates, under `Cfg`, and gives the abstract effect on the register
file. Leaves are closed by `alu_leaf`.
-/
