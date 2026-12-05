# vendored lean-sail

A copy of https://github.com/rems-project/lean-sail at commit
`e4745c82fe329f162700020dcd31da6b342473b9` (2026-11-09), with:

- `lean-toolchain` set to v4.32.2 (the toolchain iris-lean needs);
- `Sail/ConcurrencyInterfaceV1.lean` taken from xv6iris's `vendor/lean-sail`
  (https://github.com/mit-pdos/xv6iris at d4f20820, MIT): `PreSailM` is a *free
  monad* over an explicit `Outcome` event type (register/memory/trace events)
  instead of an `EStateM` state monad -- see the header of that file.  The x86
  model is generated against this V1 interface; the RISC-V model uses
  upstream's `ArchSem` free monad (`Sail/ArchSem.lean`) unchanged;
- `Sail/Sail.lean`: `main_of_sail_main` runs a V1 model through the reference
  interpreter (`PreSailM.interp`) and takes a `PaToNat` instance.

Everything else is verbatim upstream.

## License

lean-sail was split off from the Sail repository
(https://github.com/rems-project/sail, PR #1565) and is covered by Sail's
BSD two-clause licence, reproduced in `LICENSE`. `Sail/BitVec.lean` is
additionally copyright Amazon.com, Inc. or its affiliates and released under
the Apache License 2.0 (from https://github.com/leanprover/LNSym), reproduced
in `LICENSE-APACHE`.
