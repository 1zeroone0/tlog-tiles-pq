# Operating-Envelope & Failure Log (Cook)

## 2026-12-09 — Spec Grounding Against Verbatim C2SP Specs
Fetched verbatim `tlog-tiles.md`, `signed-note.md`, `tlog-checkpoint.md`, and `tlog-cosignature.md` from `C2SP/C2SP` `main` before writing `SPEC.md` v1. Caught 3 subtle spec details upfront:
1. **`0x06` ML-DSA-44 signed message is binary `CosignedSubtree`, NOT text `cosignature/v1`:** `cosignature/v1\ntime ...` is Ed25519 (`0x04`) only; `0x06` signs `struct { label[12]="subtree/v1\n\0", cosigner_name<1..255>, timestamp: u64, log_origin<1..255>, start: u64, end: u64, hash[32] }` and ignores checkpoint extension lines.
2. **No `0xff` needed for pure ML-DSA-44 log keys:** `c2sp.org/tlog-checkpoint` v1.1.0 explicitly allows `0x06` to authenticate both the log itself (`cosigner_name == origin`) and external cosigners. Hybrid `0x01` + `0x06` with the same key name is valid because key IDs differ.
3. **Exact `256^k` tile boundary:** Per `tlog-tiles.md:128-129`, a tree of size 256 has a full level-0 tile (`tile/0/000`) AND a partial level-1 tile of width 1 (`tile/1/000.p/1`). Entry bundles use `u16` big-endian lengths (65,535-byte max per leaf).

## 2026-12-09 — Fable 5.2 Adversarial Review of `SPEC.md` v1 → v2
Fable 5.2 (`claude --model fable --effort high --tools Read,Glob,Grep`) audited `SPEC.md` v1 against the 4 verbatim C2SP specs and caught **6 P0, 11 P1, and 5 P2** defects before a single line of code was written. All folded into `SPEC.md` v2 and `VERIFICATION.md`:
- **P0-1 (Rollback = signing equivocation):** Deleting orphan uncommitted entry bundles after signing `N+1` allows signing a conflicting `N+1` on restart. Fixed: strictly roll-forward recovery + commit order `entry bundle -> hash tiles -> all file & ancestor-dir fsyncs -> sign -> staging/ -> rename -> root-dir fsync`.
- **P0-2 (Vacuous soundness & pigeonhole trap):** Replaced circular path-reduction claim with collision-extraction theorems (`accept ==> claim || collision()`, zero axioms) over one uninterpreted `sha256` with `0x00`/`0x01` prefixes built inside `tlog-core`; recursive `lp2` verifiers instead of bit-twiddling loops; `mth(lh, lo, hi)` index ranges instead of `Seq::subrange`.
- **P0-3 (`0x06` `timestamp == 0` subtree confusion):** Enforced `start == 0 && timestamp != 0` in encoder and rejection of `timestamp == 0` in verifier.
- **P0-4 (Unauthenticated extension lines under `0x06`-only):** Reject non-empty extension lines unless a text-covering (`0x01`) signature verified.
- **P0-5 (`256^l` & `u64` overflows):** Separated syntactic level `0..=63` from `u64` existence `l <= 7` (max shift 56), `while k < n - k` loop, `size < u64::MAX` append guard.
- **P0-6 (`LeafRecord` scope leak):** Removed `LeafRecord` from `tlog-core` so Crate 2A stays pure C2SP opaque `&[u8]`; canonical binary `LeafRecord` moves cleanly to Repo 2B / optional `tlog-leaf`.
- **P1/P2 highlights:** Mandatory `--origin`, `staging/` outside `public/`, `flock` on directory fd, batch append API, fail-stop on `EIO`, O(log n) right-edge recovery, 16 `SimDisk` fault classes + exhaustive boundary crash points + 4 planted-bug foils + signer-history oracle, dropped HTTP server / `minimum_index` / `0x04` from v0.1.

## 2026-12-09 — Fable 5.2 Adversarial Contract-Cheater Pass (Closed Loop)
Fable 5.2 (`claude --model fable --effort high --tools Read,Glob,Grep`) attacked `spec.rs`, `contract.rs`, `lib.rs`, and `scripts/check.sh` as a contract cheater. Caught and closed every objective hole automatically:
- **Pigeonhole cheat on `spec_sha256_collision()`:** A bare `exists|a,b: Seq<u8>|` is provably `true` by pigeonhole into `[u8; 32]`, letting a cheater discharge T3/T5 vacuously! Fixed with finite, input-determined preimage sets (`spec_collision_between(spec_*_preimages, spec_tree_preimages)`).
- **Real bug in `spec_frontier_root`:** Folded left-to-right instead of right-to-left (diverged at `size = 7`). Fixed + locked with canonical `spec_frontier(lh, lo, hi)` and verified at `size = 7` in the non-vacuity witness.
- **Closed all 10 `always-Err` / `unbound-Ok` cheats:** Added canonical spec encoders (`spec_encode_tile_path`, `spec_bundle_valid`, `spec_encode_vkey`, `spec_note_bytes`, `spec_note_wf`, `spec_policy_accepts`, `spec_min_cosig_ts`) and iff contracts across all 3 traits + `leaf_hash`, `witness_init`, T1 uniqueness, T2/T4 completeness (`spec_incl_path`, `spec_cons_proof`), and T7 partial-tile prefix stability.
- **Sealed `VerifiedCheckpoint`:** Private fields + `pub(crate) fn new_verified` (ocap capability token).
- **Hardened `scripts/check.sh`:** Closed `axiom fn`, `verifier::external`, `exec_allows_no_decreases_clause`, `assume_`, `cfg(verus_keep_ghost)`, `#[path]`/`include!`/`build.rs`, `[patch]`, grep exit 2, removed `SKIP_VERUS`, and enforced exact 1-error sentinel match (`due to 1 previous error` at `lib.rs:72`) — which immediately caught two `spec_pow256` fuel misses before passing cleanly (64 verified, 0 errors in 0.65s).

## 2026-12-09 — M1a: `merkle.rs` + `tile_bundle.rs` Verified (`162 verified, 0 errors` in 1.8s)
- Fable 5.2 implemented and formally proved `MerkleContract` (T1–T7, finite-set collision extraction, O(log n) `frontier_append`, `leaf_hash`, recursive inclusion/consistency verifiers) and `TileAndBundleContract` (bidirectional tile path + entry bundle codecs, `u64` tile geometry) against the SHA-256-locked contract (`spec.rs`, `contract.rs` untouched).
- Independent `./scripts/check.sh` run passed in 3.7s warm: 0 banned constructs, `clippy -D warnings`, 12 stock-Rust unit tests, **162 verified, 0 errors** in Verus, exact 1-error sentinel failing exclusively at `lib.rs:95`.
- 44 mutation foils planted in scratch: 43/44 rejected by Verus (1 survivor was behaviour-equivalent overflow bound).

## 2026-12-09 — Triangulation Intersection C Catch (`verify_checkpoint_note` Missing `HashOracle`)
- Policy & Witness Verus Builder (`4a201983`) cleanly caught an objective contract impossibility before writing a line of code: `verify_checkpoint_note` required proving `spec_vkey_wf(vk)` (`vk.key_id == spec_key_id(...)` over uninterpreted `spec_sha256`), yet took only `<S: SignatureOracle>` with no `HashOracle` and unsealed `VerifierKey`.
- Applied Option A (strictest Ocap boundary, `spec.rs` untouched): amended `verify_checkpoint_note<H: HashOracle, S: SignatureOracle>(hasher: &H, verifier: &S, ...)` in `contract.rs` and re-pinned `CONTRACT_SHA256` (`f924c7df...`) in `scripts/check.sh`.

## 2026-12-09 — M1b Complete: `policy_witness.rs` + 23 Blind Counterexample Tests (`258 verified, 0 errors`)
- Switched smoothly to two parallel Neon 4 subagents after Fable hit its 5-hour quota (resets 9:30pm).
- `Policy Witness Verus Builder` (`4a201983`) implemented and formally verified `crates/tlog-core/src/policy_witness.rs` (`impl PolicyAndWitnessContract for VerifiedTlogCore`) and tightened `lib.rs`'s compile-time bound to all 3 locked traits.
- `Blind Counterexample Test Writer` (`d0db75b5`) wrote 23 blind tests (`crates/tlog-core/tests/blind_counterexamples.rs`) strictly from `spec.rs`, `contract.rs`, and the 4 verbatim C2SP specs (never reading impl modules) — **23/23 passed on the very first run**, including verbatim C2SP `example.com/foo+530d903a+...` real SHA-256 key-ID verification and forged `VerifierKey` rejection.
- Full `./scripts/check.sh` oracle passed cleanly: locked SHA-256 pins intact, 0 banned constructs, `cargo fmt`, `clippy -D warnings`, **35/35 stock-Rust tests**, **258 verified, 0 errors** in Verus (6.37s), exact 1-error sentinel failing exclusively at `lib.rs:98`.
