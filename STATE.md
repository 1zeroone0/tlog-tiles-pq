# State Board (`tlog-tiles-pq`)

- **Workspace:** `/Users/engineer/rr/tlog-tiles-pq` (`main`)
- **M0 (Locked Envelope):** Committed (`5c034ed`), SHA-256 pinned in `scripts/check.sh`.
- **M1a (`merkle.rs` + `tile_bundle.rs`):** **DONE** — **162 verified, 0 errors (1.8s)**, 12 unit tests, 43/44 non-equivalent mutation foils killed by Verus, sentinel verified failing exclusively at `lib.rs:95`.
- **M1b (`policy_witness.rs`):** In progress — implementing & proving `PolicyAndWitnessContract` (canonical Base64, UTF-8 + Go `unicode.IsSpace`, `vkey`, `CosignedSubtree`, `verify_checkpoint_note`, `witness_init`, `witness_advance`).
