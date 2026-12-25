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

## 2026-12-09 — M2 Complete: `tlog-crypto` (`torchwood v0.11.0`), `tlog-store`, `tlog-dst` (16-Fault Catch!), and `verify-proof` CLI
- **`tlog-crypto` + Go `filippo.io/torchwood v0.11.0` interop:** Same 32-byte seeds yield byte-for-byte identical public keys, key IDs (`41f31fed`, `d30dc388`, `24bb7dc3`), and `vkey`s across Go `crypto/ed25519` + Go stdlib `crypto/mldsa` and Rust `ed25519-dalek` 3.0.0 + `fips204 = "=0.5.0"`. All 12 Go-signed checkpoints verify in Rust, and Rust-signed standalone `0x06` + hybrid `0x01 + 0x06 + witness` checkpoints verify in Go `torchwood.VerifyCheckpoint`.
- **Real POSIX crash-consistency bug caught by `SimDisk` (`seed=4, step=3`):**
  - *Failure sequence:* Writer 1 renamed `staging/obj-1.tmp -> public/tile/entries/000.p/54` and suffered `ProcessKill` (`SIGKILL`) before `sync_dir(public/tile/entries/000.p)`. Kernel dcache survived `SIGKILL`, so Writer 2 rolled forward to size 54 and signed `(54, root_54)` without syncing the entry bundle's parent/ancestor directories. A subsequent `PowerLoss` dropped the unsynced dcache entry, rolling disk back to size 30 behind already-signed `(54, root_54)` (equivocation!). Same `ProcessKill -> PowerLoss` window existed in `mkdir_all_and_sync_new` when an earlier process died between `mkdir` and `sync_dir`.
  - *Fix:* `roll_forward_from_entries` now rewrites each uncommitted entry bundle to a fresh synced file via `write_public_object_atomic`, and `write_public_object_atomic` + `ensure_dir_synced` call `sync_dir_chain` from immediate parent all the way up through `public/`.
- **Post-fix full workspace suite:** **70/70 tests passing** (`tlog-core` 35/35, `tlog-crypto` 5/5, `tlog-store` 7/7, `tlog-dst` 20/20 [218 exhaustive crash points + 256 seeds + 4/4 foils killed + `1..=600` differential], `verify-proof` 3/3), 0 clippy warnings, zero `unsafe`.

## 2026-12-09 — Final Fable 5.2 Adversarial Audit & `v0.1.0` Hardening
Fable 5.2 ran a read-only end-to-end audit across `policy_witness.rs`, `tlog-crypto`, `tlog-store`, `tlog-dst`, `verify-proof`, `scripts/check.sh`, and docs (**Verdict: GO** after closing 3 P0 doc/test items and recommended P1s):
- **Stock offline ergonomics (P0-1):** Marked the live Rust→Go `torchwood` subprocess test `#[ignore]` so `cargo test --workspace` runs 100% offline with zero Go installation required (runnable via `cargo test -p tlog-crypto -- --ignored`).
- **Verified frontier inside `tlog-store` (P1-1):** Replaced unverified `frontier_push` in `LogStore::advance_frontier` with `VerifiedTlogCore::frontier_append`.
- **Mid-file partial-bundle bitrot guard (P1-2):** `write_entry_bundles` now verifies re-read partial entry bundles against the committed L0 hash tile before extending, poisoning the store on mismatch instead of silently signing over corrupted history (+ regression test).
- **C2SP full-tile fallback in `proofs.rs` (P1-6):** `TileReader::load_tile` now falls back from a GC'd partial tile (`tile/<L>/<N>.p/<W>`) to the superseding full tile (`tile/<L>/<N>`) truncated to `W` hashes, restoring historical inclusion verification after partial-tile GC (+ store & CLI regression tests).
- **Tightened `scripts/check.sh` & Ocap surface (P1-3, P1-5):** Expanded forbidden-construct scan (`cfg!`, `cfg(not(`, `#[verifier(`, `cfg!(debug_assertions)`), asserted explicit `[1-9][0-9]* verified, 0 errors` in Verus output, removed `LogStore::signer()` getter, and added a deterministic regression test for the seed-4 `SIGKILL → roll-forward → PowerLoss` bug.
- **Doc honesty pass (P0-2, P0-3, P1-4, P1-7, P1-8):** Updated `VERIFICATION.md`, `PRINCIPLES.md`, and `README.md` to state exact dual toolchain versions (`rustc 1.98.0` + Verus `1.99.1`), `scripts/check.sh` vs. hosted CI, `VerifiedCheckpoint` scope, scratch foil provenance, and exact DST/durability boundaries.

## 2026-12-09 — `v0.1.1` Cold-Review Hardening (`VerifiedCheckpoint<H, S>`, `cap-std` `RealFs`, Real PQ DST, Hosted CI)
Addressed every actionable finding from cold-context Neon 4 + Fable 5.2 reviews:
- **Closed `VerifiedCheckpoint` / `WitnessState` binding gap:** Parameterized `VerifiedCheckpoint<H, S>` and `WitnessState<H, S>` with `PhantomData<(H, S)>` (compile-time hash & signature oracle type binding), sealed `WitnessState`'s fields private, stored verified `required_vkeys` inside both structs, and proved `WitnessError::PolicyMismatch` in Verus (**270 verified, 0 errors** in 6.55s). Re-pinned `SPEC_SHA256` and `CONTRACT_SHA256` in `scripts/check.sh`.
- **Upgraded `RealFs` to OS directory-capability confinement (`cap-std 3.4.6`):** Replaced path-string `std::fs` operations with `cap_std::fs::Dir` (`openat2(RESOLVE_BENEATH)` on Linux, `O_NOFOLLOW` traversal on macOS), added parent-directory `fsync` on new root creation, and added a real symlink-escape + `..` traversal rejection test while keeping `unsafe_code = "forbid"` across the entire workspace.
- **Expanded PQ fault coverage:** Generalized the 16-fault randomized DST harness to run **32 seeds with real `RealHybridSigner` (Ed25519 + FIPS 204 ML-DSA-44 `0x06`) + `RealSignatureOracle`** alongside the 256 fast seeds (both configurable via `TLOG_DST_PQ_SEEDS` / `TLOG_DST_SEEDS`).
- **De-hardcoded `scripts/check.sh` & added hosted GitHub Actions CI (`.github/workflows/ci.yml`):** CI now publicly verifies both stock Rust + live Go `filippo.io/torchwood v0.11.0` interop AND pinned Verus `0.2026.10.18.7d82994` (`270 verified, 0 errors` + exact-1-error non-vacuity sentinel).
- **Linux CI catch (`cap-std` `O_PATH` -> `EBADF`):** First Ubuntu CI run caught that `cap_std::fs::Dir::open_dir`/`try_clone` opens directory fds with `O_PATH` on Linux (where `flock`/`fsync` return `EBADF`, whereas macOS succeeded). Fixed `open_dir_as_file` to use `Dir::open(rel)` (`O_RDONLY` via `openat2(RESOLVE_BENEATH)`).

## 2026-12-24 — Hardening, `tlog-publish`, and Three Opus 5.6 Reviews (Unreleased)

Bugs by what found them. Each reviewer was an Opus 5.6 agent that had not seen the work before. The commit messages have the fixes in detail and the rejected alternatives.

**Checking the code against its claims**

- **Memory from a signed number:** `audit-dir` reserved memory for every tile that a checkpoint claimed. A signed note claiming 2^62 entries aborted the process.
- **Empty log with a made-up root:** `verify-proof checkpoint` printed OK. The pinned contract allows it, so the callers check that root now.
- **Rewritten history signed after a lost checkpoint:** recovery rebuilt the log from its entries alone. With "FAIL" changed to "PASS" and the checkpoint deleted, it signed the new version. Entries must match the tiles now.
- **Statements that contradict each other:** the store signed a larger tree with an earlier time than its last one. In C2SP, a signature claims that its tree is the largest at its time.
- **Precondition erased in stock Rust:** `frontier_append` with too few peaks panicked, and with wrong ones returned a wrong root. `VerifiedFrontier` checks them at run time.
- **Folder not synced after a kill:** a process killed between creating the log's folder and syncing its parent left a folder that a later power loss could remove, after the log had signed.

**Planted bugs**

- **Random crashes that came too early:** they were drawn from the first 14 system calls of an append, so none of 943 hit the publishing of a checkpoint, and a recovery that deleted files too early passed. They are drawn from all calls now.
- **Gate that could be talked around:** six of eight planted spellings of `cfg` got past `check.sh`. A second Verus run replayed old output and proved nothing.
- **Proof checked against itself:** the builder of inclusion proofs took the root from the same tiles as the proof, so a damaged tile could pass. No test noticed when the check was removed.

**Review of the store**

- **Second history after a lost checkpoint:** the first fix still guessed that a log without a checkpoint was new. With one bundle and its tile lost as well, it started again from zero. Creating a log signs its empty tree now, so a missing checkpoint always means damage.
- **Damage copied into published files:** an append built new tiles from a damaged one and noticed only afterwards.
- **Time never compared:** a signer with its own clock could return another time than the store had asked for.

**Reviews of `verify-proof` and `tlog-publish`**

- **"Yes" to a file named `-h`:** any argument `-h` printed the usage and exited with 0, the code for "verified".
- **Claim that was too strong:** a valid result was said to show that the witnesses had not seen the result before. Logging a new prediction, and then the old result again, passes every check. The documentation claims less now, and the demo shows it.
- **Half a proof:** a kill or a full disk while the proof was written left a partial file that every later run refused to replace.
- **Files of the user deleted:** opening a log emptied `staging/`, also in a folder that was no log.
- **Log blocked until 2099:** one run with a wrong clock made the store refuse every earlier time. The clocks of the witnesses are compared first now.
- **Entry hidden by a flipped bit:** the search for an existing entry trusted the tiles, so the entry was logged twice. The search must give the signed root now.
- **3.1 GB for a 0.5 MB policy:** each group copied the keys of its members.

**Repeating the tests**

- **Test that failed in 16 of 200 runs:** a client killed between connecting and sending its request left the test's own witness in an endless loop. The tool was right to give up after 30 seconds.
