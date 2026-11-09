import JuicySteak.Proc.Bridge

/-!
# ISA bridge: register-register ALU instructions (OP and OP-32)

Each lemma runs one Sail `cycle` on the instruction word with symbolic register
indices and immediates, under `Cfg`, and gives the abstract effect on the register
file. Leaves are closed by `alu_leaf`.
-/
