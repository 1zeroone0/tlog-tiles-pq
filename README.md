# tlog-tiles-pq

Verus-verified C2SP [`tlog-tiles`](https://c2sp.org/tlog-tiles) transparency log with post-quantum [`0x06` ML-DSA-44](https://c2sp.org/tlog-cosignature) checkpoints, roll-forward crash-consistent storage verified under 16-fault `SimDisk` DST, and a standalone offline verifier CLI.

**Forkable without Verus:** `cargo test --workspace` compiles and passes on stock stable Rust (`verus!` proof code erases cleanly). `./scripts/check.sh` enforces `cargo-verus verify`, SHA-256-locked contracts, and an exact-1-error non-vacuity sentinel.

## Architecture

| Crate | Toolchain | Role |
|---|---|---|
| [`crates/tlog-core`](crates/tlog-core) | **Verus** + stock `cargo` | Pure sans-IO core: locked `spec.rs` + `contract.rs` (SHA-256 pinned), RFC 9162 inclusion/consistency verifiers (finite-set collision extraction, zero axioms), O(log n) canonical frontier append, bidirectional C2SP tile-path/bundle/Base64/`vkey`/`CosignedSubtree`/signed-note codecs, sealed `VerifiedCheckpoint` ocap token, and monotonic witness state machine (`unsafe_code = "forbid"`). |
| [`crates/tlog-crypto`](crates/tlog-crypto) | Stock `cargo` | Trusted crypto edge: `sha2`, `ed25519-dalek` 3.0.0 (`verify`), `fips204 = "=0.5.0"` (pure Rust ML-DSA-44 `0x06`, zero `unsafe`, ACVP-covered), self-verify-before-publish hybrid signer, and bidirectional Go `filippo.io/torchwood v0.11.0` golden vectors. |
| [`crates/tlog-store`](crates/tlog-store) | Stock `cargo` | Ocap `StoreFs` + `CheckpointSigner` roll-forward crash-consistent store (`staging/` outside `public/`, dir-fd `flock` + fork PID guard, O(log n) right-edge recovery, untrusted tile-based proof builder self-checked by `VerifiedTlogCore`). |
| [`crates/tlog-dst`](crates/tlog-dst) | Stock `cargo` | Seeded `SimDisk` separating volatile page cache/dcache from durable platter state: 16 fault classes, 218 exhaustive syscall-boundary crashes (`0→1`, `255→256`, `256→257`, `65535→65536`), 256-seed fault suite, signer-history non-equivocation oracle, 4 planted-bug foils, and `1..=600` differential tile-proof suite. |
| [`crates/verify-proof`](crates/verify-proof) | Stock `cargo` | Zero-extra-dep standalone offline CLI (`checkpoint`, `inclusion`, `consistency`, `audit-dir`). |

## Quickstart

```bash
# Stock Rust tests & strict clippy (zero Verus required)
cargo test --workspace
cargo clippy --workspace --all-targets -- -D warnings

# Full verification oracle (SHA-256 contract pins, escape-hatch scan, fmt, clippy, 70 tests, Verus, 1-error sentinel)
./scripts/check.sh

# Offline CLI verification
cargo run -p verify-proof -- checkpoint --origin <origin> --vkey <vkey> --checkpoint <file>
cargo run -p verify-proof -- inclusion --origin <origin> --vkey <vkey> --checkpoint <file> --tiles <dir> --index <n> --entry <file>
cargo run -p verify-proof -- consistency --origin <origin> --vkey <vkey> --old <cp1> --new <cp2> --tiles <dir>
cargo run -p verify-proof -- audit-dir --origin <origin> --vkey <vkey> --log-dir <dir>
```

## Verification Status & What Is Not Covered

See [`VERIFICATION.md`](VERIFICATION.md) for the full ledger and [`LOG.md`](LOG.md) for the raw engineering failure log (including the pigeonhole proof-cheat caught during contract hardening and the POSIX `SIGKILL → PowerLoss` rollback bug caught by `SimDisk` on seed 4).

- **Verus Proven (`tlog-core`):** **258 verified, 0 errors (6.37 s)**, zero `assume`/`admit`/`external_body`/`unsafe`, exact 1-error non-vacuity sentinel (`lib.rs:98`), 43/44 non-equivalent mutation foils killed by Verus, 23/23 blind C2SP counterexamples passing on the first run.
- **Cross-Language Interop (`tlog-crypto`):** Byte-for-byte key/key-ID/`vkey`/`CosignedSubtree` parity and bidirectional checkpoint verification against Go `filippo.io/torchwood v0.11.0`.
- **Crash Consistency (`tlog-dst`):** 218 exhaustive boundary crash points, 256 seeded fault runs across 16 fault classes, 4/4 planted-bug foils killed, 0 equivocations.
- **Trusted / Not Covered:** SHA-256 collision resistance, Ed25519/ML-DSA-44 unforgeability, OS physical `F_FULLFSYNC`/`fsync` durability (simulation-only for power loss), local disk+key backup-restore rollback (requires external witnesses), and multi-writer distributed witness quorum (deferred post-v0.1).
