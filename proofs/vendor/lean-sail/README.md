# vendored lean-sail (free-monad V1 interface)

Taken verbatim from xv6iris's `vendor/lean-sail`
(https://github.com/mit-pdos/xv6iris at d4f20820), which is a copy of https://github.com/rems-project/lean-sail at commit
`17f8a54a72276e2c8281300c49d2df94bc18b873` (2026-09-02), with:

- `lean-toolchain` bumped to v4.32.2 (the toolchain iris-lean needs);
- `Sail/ConcurrencyInterfaceV1.lean` rewritten so that `PreSailM` is a *free
  monad* over an explicit `Outcome` event type (register/memory/trace events)
  instead of an `EStateM` state monad -- see the header of that file.  The
  primitive surface used by Sail's Lean backend is unchanged;
- `Sail/Sail.lean`: `main_of_sail_main` runs the model through the new
  reference interpreter (`PreSailM.interp`) and takes a `PaToNat` instance.

Everything else is verbatim upstream.

## License

lean-sail was split off from the Sail repository
(https://github.com/rems-project/sail, PR #1565) and is covered by Sail's
BSD two-clause licence, reproduced in `LICENSE`. `Sail/BitVec.lean` is
additionally copyright Amazon.com, Inc. or its affiliates and released under
the Apache License 2.0 (from https://github.com/leanprover/LNSym), reproduced
in `LICENSE-APACHE`.
