# State Board (`tlog-tiles-pq`)

- **Workspace:** `/Users/engineer/rr/tlog-tiles-pq` (`main`)
- **M0 (`5c034ed`):** Locked SHA-256 contract envelope (`spec.rs` + `contract.rs`) & hardened oracle.
- **M1 (`dc934a2`, `a4bc793`):** `tlog-core` 100% Verus-verified (**258 verified, 0 errors** in 6.37s) + 23/23 blind C2SP tests passing first run.
- **M2 (Ready to commit):**
  - `tlog-crypto`: pure Rust `fips204 = "=0.5.0"` + `ed25519-dalek` 3.0.0 + bidirectional Go `filippo.io/torchwood v0.11.0` interop (5/5 tests).
  - `tlog-store`: roll-forward crash-consistent store + tile proof builder (fixed real `SIGKILL -> PowerLoss` dcache bug caught by `SimDisk` seed 4; 7/7 tests).
  - `tlog-dst`: 16-fault `SimDisk`, 218 exhaustive boundary crashes, 256-seed fault suite, 4/4 planted foils killed, `1..=600` differential proofs (20/20 tests).
  - `verify-proof`: standalone offline CLI + binary integration tests (3/3 tests).
- **Next:** Final Fable 5.2 adversarial audit of `policy_witness.rs` + `tlog-store` + `tlog-dst` once Fable resets at 9:30pm, then tag `v0.1.0` and push to GitHub!
