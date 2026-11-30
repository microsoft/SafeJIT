# The Sail RISC-V model

`tools/regen_model.sh` compiles the Sail RISC-V model to Lean in `Lean_RV64D/`
(not committed). Its inputs come from
[xv6iris](https://github.com/mit-pdos/xv6iris) at d4f20820 (MIT):

* `sail-config-rv64d.json`: the resolved sail-riscv configuration (verbatim);
* `sail-modules.txt`: the Sail modules to compile, plus `FD_instructions`;
* `Xv6Extras.lean`: hand-written realisations of the Sail platform hooks
  (verbatim; the regen script checks the generated copy is identical).

These files are covered by xv6iris's MIT license (`LICENSE-xv6iris`); the
configuration and the generated model derive from
[sail-riscv](https://github.com/riscv/sail-riscv), BSD two-clause (`LICENCE`).
