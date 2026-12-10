# tlog-tiles-pq

[![CI](https://github.com/1zeroone0/tlog-tiles-pq/actions/workflows/ci.yml/badge.svg)](https://github.com/1zeroone0/tlog-tiles-pq/actions/workflows/ci.yml)

A C2SP [`tlog-tiles`](https://c2sp.org/tlog-tiles) transparency log in Rust with a **Verus-verified sans-IO core**, post-quantum [`0x06` ML-DSA-44](https://c2sp.org/tlog-cosignature) checkpoints, **simulation-tested** roll-forward storage (`cap-std` directory confinement), and an offline verifier CLI.

- **Verified core ([`tlog-core`](crates/tlog-core)):** `270 verified, 0 errors` in Verus (0 `unsafe`, 0 `assume`/`admit`, verified in CI) across RFC 9162 Merkle proofs, C2SP codecs, and monotonic witness transitions where `VerifiedCheckpoint<H, S>` and `WitnessState<H, S>` bind both the oracle types `(H, S)` and exact `required_vkeys` policy. Checked against SHA-256-pinned `spec.rs`/`contract.rs` and an exact-1-error non-vacuity sentinel.
- **Post-quantum wire interop ([`tlog-crypto`](crates/tlog-crypto)):** Trusted pure-Rust Ed25519 (`0x01`) + FIPS 204 ML-DSA-44 (`0x06` over binary `CosignedSubtree` `subtree/v1\n\0`) with byte-identical key IDs and bidirectional checkpoint interop tests against Go [`filippo.io/torchwood v0.11.0`](https://pkg.go.dev/filippo.io/torchwood).
- **Crash-consistency simulation ([`tlog-store`](crates/tlog-store), [`tlog-dst`](crates/tlog-dst)):** Roll-forward storage backed by `cap-std::fs::Dir` (`openat2(RESOLVE_BENEATH)` on Linux, `O_NOFOLLOW` on macOS) and tested in simulation across 16 `SimDisk` fault classes, 218 exhaustive syscall-boundary crashes, 256 fast seeds, and 32 real ML-DSA-44 hybrid seeds.
- **Runs on stock Rust:** `cargo test --workspace` runs offline with no Verus or Go required (`verus!` proof code erases cleanly).

> **Real bug caught by `tlog-dst` before release (`seed=4`):** Writer 1 died via `SIGKILL` after renaming a new entry bundle into `public/` but before `sync_dir`. Writer 2 rolled forward from surviving kernel dcache and signed the checkpoint; a subsequent `PowerLoss` dropped the unsynced dcache entry, rolling the disk back behind the signed checkpoint. Fixed by rewriting/syncing uncommitted bundles and syncing the ancestor dir chain on roll-forward — see [`LOG.md`](LOG.md) and the deterministic regression test in [`dst_suite.rs`](crates/tlog-dst/tests/dst_suite.rs).

## Crates

| Crate | What it does |
|---|---|
| [`tlog-core`](crates/tlog-core) | Pure sans-IO Verus-verified Merkle verifier, frontier append, C2SP tile/bundle/note codecs, and policy-bound witness state machine. |
| [`tlog-crypto`](crates/tlog-crypto) | Trusted SHA-256, Ed25519 (`ed25519-dalek` 3.0), pure-Rust ML-DSA-44 (`fips204 = "=0.5.0"`), hybrid signer, and Go `torchwood v0.11.0` interop tests. |
| [`tlog-store`](crates/tlog-store) | `StoreFs` trait + `cap-std` confined `RealFs` (zero `unsafe`), 6-step roll-forward commit store (`staging/` outside `public/`), O(log n) recovery, and untrusted tile-based proof builder (self-checked by `tlog-core`). |
| [`tlog-dst`](crates/tlog-dst) | Seeded `SimDisk` (separate volatile page cache vs. durable platter), 16 fault classes, exhaustive boundary crashes, real PQ + fast multi-seed runs (`TLOG_DST_SEEDS` / `TLOG_DST_PQ_SEEDS`), and `1..=600` differential proof checks. |
| [`verify-proof`](crates/verify-proof) | Standalone offline CLI (`checkpoint`, `inclusion`, `consistency`, `audit-dir`) with no third-party CLI dependencies. |

## Quickstart

```bash
# Run all offline tests on stock Rust (no Verus or Go needed)
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings

# Optional: live Rust -> Go filippo.io/torchwood v0.11.0 interop test (requires Go 1.27+)
cargo test -p tlog-crypto -- --ignored

# Verify an offline checkpoint or tile directory
cargo run -p verify-proof -- checkpoint --origin <origin> --vkey <vkey> --checkpoint <file>
cargo run -p verify-proof -- inclusion --origin <origin> --vkey <vkey> --checkpoint <file> --tiles <dir> --index <n> --entry <file>
cargo run -p verify-proof -- consistency --origin <origin> --vkey <vkey> --old <cp1> --new <cp2> --tiles <dir>
cargo run -p verify-proof -- audit-dir --origin <origin> --vkey <vkey> --log-dir <dir>

# Full verification script (contract SHA-256 pins, escape-hatch scan, fmt, clippy, tests, Verus, sentinel)
./scripts/check.sh
```

## What Is Not Proven / Out of Scope (`v0.1.1`)

- **Trusted (outside Verus):** SHA-256 / Ed25519 / ML-DSA-44 cryptography (`fips204` has ACVP coverage but no third-party audit), storage I/O and physical OS `F_FULLFSYNC`/`fsync` durability (power loss is simulated in `SimDisk`, not tested on physical power cuts), and local disk+key backup-restore rollback (requires external witnesses).
- **Out of scope:** HTTP server, pruning, `0x04`/arbitrary-subtree cosignatures, and multi-writer witness quorum.
- Full ledger in [`VERIFICATION.md`](VERIFICATION.md); failure and bug log in [`LOG.md`](LOG.md).
