# State Board (`tlog-tiles-pq`)

- **Released:** `v0.1.1` on `main`
- **Unreleased:** hardened store and verifier, `tlog-publish`, and the FlashProve example, on `harden-and-publish`. [`LOG.md`](LOG.md) has the bugs, the commit messages the reasoning.
- **M0 (`5c034ed`):** Locked SHA-256 contract envelope (`spec.rs` + `contract.rs`) & hardened `scripts/check.sh`.
- **M1 (`dc934a2`, `a4bc793`):** `tlog-core` 100% Verus-verified + 23/23 blind C2SP counterexamples passing first run.
- **M2 (`251a00d`):** Built `tlog-crypto` (bidirectional Go `filippo.io/torchwood v0.11.0`), `tlog-store` (roll-forward store + tile proof builder; caught & fixed seed-4 `SIGKILL → PowerLoss` dcache bug), `tlog-dst` (16-fault `SimDisk`, 218 exhaustive crashes, 256 seeds, `1..=600` differential), and `verify-proof` CLI.
- **`v0.1.0` (`42b51f4`):** Closed Fable 5.2 final audit findings and published `1zeroone0/tlog-tiles-pq`.
- **`v0.1.1` (Hardening):** Closed `VerifiedCheckpoint<H, S>` / `WitnessState<H, S>` oracle + policy binding (**270 verified, 0 errors**), upgraded `RealFs` to `cap-std::fs::Dir` (`openat`) + root-parent `fsync`, added 32-seed real ML-DSA-44 hybrid randomized DST + env overrides, de-hardcoded `scripts/check.sh`, and added GitHub Actions CI running Rust, Go `torchwood`, and pinned Verus.
