# Verification & Uncovered-Assumptions Ledger (Crate 2A)

*Brooker "What is not covered?" discipline: nothing is marked Proven unless CI checks it with zero `assume`/`admit`/`assume_specification`/`unsafe` and an exact-assertion failing non-vacuity witness.*

| Component / Property | Target Status (v0.1) | Mechanism | Notes / What Is Not Covered |
|---|---|---|---|
| RFC 9162 Merkle math, T1–T5 inclusion/consistency (collision-extraction), T6 frontier append, T7 tile immutability (`tlog-core`) | **Planned: Verus Proven** | `cargo-verus verify` + blind counterexamples + mutation foils | Collision resistance of SHA-256 is Trusted (uninterpreted `sha256`, zero axioms) |
| T8 bidirectional codecs (tile path, entry bundle, canonical Base64, signed-note, checkpoint, `vkey`, `CosignedSubtree`) & T9–T10 policy/witness rules (`tlog-core`) | **Planned: Verus Proven** | `cargo-verus verify` + exact-line non-vacuity & per-theorem satisfiability witnesses | Spec encoder definitions are trusted until pinned against C2SP worked examples & golden vectors; Unicode-space table is pinned to Go `unicode.IsSpace` in `spec.rs`; `VerifiedCheckpoint` is sealed (ocap token) |
| Tile-based proof generation (`tlog-store`) | **Untrusted + Differentially Tested** | Output always checked by Verus-verified verifier + differential tests vs. raw-leaf reference | Completeness tested, not Verus-proved; soundness enforced by verified verifier |
| SHA-256, strict Ed25519 (`0x01`), FIPS 204 ML-DSA-44 (`0x06`) (`tlog-crypto`) | **Trusted + Interop Tested** | Pinned crypto crates + Go/C2SP accept vectors + hand-built rejection vectors | Outside Verus TCB |
| Roll-forward crash consistency (`tlog-store`) | **Planned: Exhaustive + Seeded DST (Simulation-Only for Power Loss)** | `SimDisk` (16 fault classes, exhaustive boundary crashes, 4 planted-bug foils, signer-history oracle) | Real OS `SIGKILL` tests process crash only (page cache survives); physical power-loss durability (`F_FULLFSYNC`/`fsync`) is Trusted / simulation-only |
| Single-writer exclusion (`flock` on dir fd + `getpid()`) | **Planned: Tested (Single-Host Advisory)** | Multi-process lock test | Advisory on NFS/FUSE; does NOT prevent copying the log directory + signing key onto another host |
| Backup-restore / snapshot rollback | **Not Preventable Locally** | External witness detection tested in DST | A restored local filesystem + key can re-sign a fork; mitigated only by external witnesses |
| Verus, Z3, `rustc`, and C2SP spec pin | **Trusted Base** | Pinned toolchain & C2SP commit hash | Outside proof boundary |
| HTTP server, pruning, `0x04`/subtree cosigs, multi-writer witness quorum (Lean/Veil) | **Out of Scope (v0.1)** | Deferred | — |
