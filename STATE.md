# State Board (`tlog-tiles-pq`)

- **Workspace:** `/Users/engineer/rr/tlog-tiles-pq` (`main`, `v0.1.0`)
- **M0 (`5c034ed`):** Locked SHA-256 contract envelope (`spec.rs` + `contract.rs`) & hardened `scripts/check.sh`.
- **M1 (`dc934a2`, `a4bc793`):** `tlog-core` 100% Verus-verified (**258 verified, 0 errors**) + 23/23 blind C2SP counterexamples passing first run.
- **M2 (`251a00d`):** Built `tlog-crypto` (bidirectional Go `filippo.io/torchwood v0.11.0`), `tlog-store` (roll-forward store + tile proof builder; caught & fixed seed-4 `SIGKILL → PowerLoss` dcache bug), `tlog-dst` (16-fault `SimDisk`, 218 exhaustive crashes, 256 seeds, `1..=600` differential), and `verify-proof` CLI.
- **Final Audit & `v0.1.0` Closeout:** Closed all P0 + P1 findings from Fable 5.2's final adversarial audit (`VerifiedTlogCore::frontier_append` in `tlog-store`, partial-bundle bitrot check before extend, C2SP full-tile fallback in `proofs.rs`, `#[ignore]` on Go subprocess test, deterministic seed-4 regression test, hardened `scripts/check.sh`, honest `VERIFICATION.md`, 7-second-scan `README.md`).
