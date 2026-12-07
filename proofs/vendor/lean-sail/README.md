# vendored lean-sail

A copy of https://github.com/rems-project/lean-sail at commit
`e4745c82fe329f162700020dcd31da6b342473b9` (2026-11-09), with:

- `lean-toolchain` set to v4.36.0 (the toolchain iris-lean needs).

Everything else is verbatim upstream. Both models are generated against its
`ArchSem` free monad (`Sail/ArchSem.lean`).

## License

lean-sail was split off from the Sail repository
(https://github.com/rems-project/sail, PR #1565) and is covered by Sail's
BSD two-clause licence, reproduced in `LICENSE`. `Sail/BitVec.lean` is
additionally copyright Amazon.com, Inc. or its affiliates and released under
the Apache License 2.0 (from https://github.com/leanprover/LNSym), reproduced
in `LICENSE-APACHE`.
