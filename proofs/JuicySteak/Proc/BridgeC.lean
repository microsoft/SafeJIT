import JuicySteak.Proc.Bridge

/-!
# ISA bridge: control transfer (branches, JAL, JALR)

Immediates are given as the raw instruction fields, in the order the decoder
reassembles them. A branch's new `PC` is an `if` on the abstract condition. `jalr`
clears bit 0 of the target. Leaves are closed by `ctl_leaf`.
-/
