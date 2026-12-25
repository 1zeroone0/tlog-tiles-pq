# tlog-tiles-pq

[![CI](https://github.com/1zeroone0/tlog-tiles-pq/actions/workflows/ci.yml/badge.svg)](https://github.com/1zeroone0/tlog-tiles-pq/actions/workflows/ci.yml)

Post-quantum transparency log with a proven verifier and crash-tested storage.

An append-only Merkle log holds a publisher to what it has said, without trusting it to keep the record. That takes a verifier that accepts no false proof, a log that never signs two histories, and a witness that remembers the last one signed.

`tlog-core` decides which proofs, signatures, and log updates to accept. It is pure Rust without I/O, proven in Verus against pinned specifications of RFC 9162 and [C2SP](https://c2sp.org). `tlog-store` keeps the log on disk and finishes interrupted appends. A simulated disk crashes it after each system call and checks that no acknowledged entry is lost and no signed tree is contradicted.

Checkpoints carry Ed25519 and ML-DSA-44 signatures, and witnesses cosign them only if they extend the last one they saw. Tiles, checkpoints, cosignatures, policies, and proofs follow C2SP, so Go's [`torchwood`](https://pkg.go.dev/filippo.io/torchwood) checks these proofs and its `litewitness` cosigns this log, both in the tests.

## What a Proof Shows

A lab logs a prediction, then the result, then tries to look better. From `cargo run --example demo`:

```text
  Show "Model 7 scored 74%." with the old proof.
    Refused: the document is not in the signed tree: RootMismatch.

  Write a new log with the better result, and ask the witness to sign that.
    Refused: the witness witness.example refused to sign: this tree does not contain the last one it signed (RootMismatchAtEqualSize).

  Restore a backup from before the result, and go on from there.
    Refused: the witness witness.example says that it signed for 2 entries, but this copy of the log has 1.

  Log "Model 7 will score about 60%." now, and then the same result again.
    Accepted. Only the whole log shows that it holds this result 2 times, and that a
    prediction that failed came first.
```

The last attempt marks the limit. A proof orders two log entries; it does not show that the result was unknown before, or that the prediction was the only one. One log per question, with only its first entry accepted, rules out other predictions. [`flashprove.rs`](crates/tlog-publish/examples/flashprove.rs) does that for the model commitments that [FlashProve](https://github.com/anthropics/FlashProve) clients have to bring.

## Publishing

`tlog-publish` logs the SHA-256 of a document and collects the witnesses' signatures. `verify-proof` works offline from the documents, their proofs, and a policy file:

```sh
cargo install --locked --path crates/tlog-publish
cargo install --locked --path crates/verify-proof

tlog-publish new-key    --origin example.com/lab --key lab.key    # prints the log lines of lab.policy
tlog-publish commitment --policy lab.policy --key lab.key --log lab-log --commitment plan.md
tlog-publish result     --policy lab.policy --key lab.key --log lab-log --commitment plan.md --result result.md
verify-proof result     --policy lab.policy --commitment plan.md --result result.md
```

The [policy file](https://c2sp.org/tlog-policy) names the keys of the log and of each witness that must sign. At least one witness is required, and [`litewitness`](https://pkg.go.dev/filippo.io/torchwood/cmd/litewitness) is one to run:

```text
log example.com/lab+2e00fb47+AYLzn+q1…
log example.com/lab+43e76b1b+BhzICxzO…
witness w <key of the witness> https://witness.example/
quorum w
```

Proofs are written next to the documents, as `plan.md.tlog-proof`. The first one is worth keeping: a later proof covers a larger tree and may no longer show the order.

## Crates

- **`tlog-core`:** Merkle proofs, C2SP formats, signature policy, and witness updates
- **`tlog-crypto`:** SHA-256, Ed25519, and ML-DSA-44, which the proofs take as given
- **`tlog-store`:** tiles and checkpoints on disk, crash recovery, and proofs built from tiles
- **`tlog-dst`:** simulated disk and deterministic fault injection
- **`tlog-publish`:** publisher, witness client, and command-line tool
- **`verify-proof`:** offline verifier and command-line tool

## Where to Look

| Path | What to inspect |
|---|---|
| `crates/tlog-core/src/contract.rs` | Specification of every proven function, pinned by SHA-256. |
| `crates/tlog-core/src/frontier.rs` | Shortest complete proof: appending a leaf gives the root of the longer list. |
| `crates/tlog-store/src/store.rs` | Write order that makes a crash safe, in `commit`. |
| `crates/tlog-dst/tests/dst_suite.rs` | Crashes after each system call, 256 random histories, and four planted bugs that must be caught. |
| `crates/tlog-publish/tests/cli.rs` | The real program, killed at 40 moments of a run and cosigned by `litewitness`. |
| `VERIFICATION.md` | What is proven, tested, and trusted, and what none of it covers. |
| `LOG.md` | Bugs found so far, and what found them. |

Research code, without an outside audit.

## Running Checks

Runs on any machine with Rust 1.89:

```sh
cargo run --example demo
cargo test --workspace
```

Requires Go 1.27 and a network connection:

```sh
cargo test --workspace -- --ignored             # torchwood checks proofs, litewitness cosigns
```

Requires [Verus](https://github.com/verus-lang/verus) 0.2026.10.18:

```sh
scripts/check.sh                                # proofs, lints, and all tests that need only Rust
```

Requires Linux and a FlashProve checkout:

```sh
FlashProve/build.sh fetch                       # its pinned compiler
cargo run --example flashprove -- FlashProve    # its verifier, with commitments from the log
```
