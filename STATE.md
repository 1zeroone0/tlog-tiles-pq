# State Board (`tlog-tiles-pq`)

- **Workspace:** `/Users/engineer/rr/tlog-tiles-pq` (`main`)
- **M0 (Locked Envelope):** Committed (`5c034ed`); amended `verify_checkpoint_note` with `HashOracle` after Intersection C catch (`CONTRACT_SHA256` re-pinned).
- **M1 (`tlog-core` 100% Verified + Blind Suite):** **DONE**
  - All 3 locked contracts implemented & proven on `VerifiedTlogCore`: `merkle.rs`, `tile_bundle.rs`, `policy_witness.rs`.
  - `./scripts/check.sh`: **PASS** — **258 verified, 0 errors** (6.37s Verus), **35/35 stock-Rust tests** (12 unit + 23 blind C2SP counterexamples passing first run), 0 banned constructs, exact 1-error sentinel at `lib.rs:98`.
- **Next (M2):** `tlog-crypto` (`sha2`, `ed25519-dalek` 3.0.0, `fips204 = "=0.5.0"` + `torchwood` v0.11.0 golden vectors), `tlog-store` (roll-forward crash-consistent store + tile proof generator), `tlog-dst` (16-fault `SimDisk` + exhaustive boundary crashes + 4 foils), and `verify-proof` CLI. (Plus Fable 5.2 adversarial audit of `policy_witness.rs` once quota resets at 9:30pm.)
