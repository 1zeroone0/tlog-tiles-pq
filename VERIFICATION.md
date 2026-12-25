# Verification

What is proven, tested, and trusted, and what none of it covers.

**Proven** means verified with Verus by [`scripts/check.sh`](scripts/check.sh) and [CI](.github/workflows/ci.yml): **288 verified, 0 errors**. The script also guards what that number means:

- No `assume`, `admit`, `unsafe`, or conditional compilation in `tlog-core`
- `spec.rs` and `contract.rs` pinned by SHA-256, so the specification cannot change unnoticed
- One deliberately false claim, which must fail, and must be the only one that does

| Part | Status | Evidence | Not covered |
|---|---|---|---|
| Merkle proofs, leaf hashes, tile geometry (`merkle.rs`) | **Proven** | A proof is accepted exactly when the RFC 9162 computation gives the signed root. Accepting a wrong entry takes a SHA-256 collision between two inputs that the theorem names. | SHA-256 itself, an unknown function to the proofs. |
| Appending (`frontier.rs`) | **Proven** | The new root is the root of the longer list. Hashes read back from disk are used only if they give the signed root. | `MerkleContract::frontier_append` has a precondition that stock Rust does not check. The store uses `VerifiedFrontier`, which has none. |
| Tile paths, entry bundles, keys, signed notes (`tile_bundle.rs`, `policy_witness.rs`) | **Proven** | Each decoder accepts exactly what the specified encoder writes. | Whether the specification matches C2SP. That rests on 23 tests, written from the specification and the C2SP texts without seeing the implementation, and on the comparison with Go. |
| Signature policy, witness updates (`policy_witness.rs`) | **Proven** | A checkpoint needs a valid signature from every required key. A witness moves only to a tree that extends its last one. | Callers must pass the real hash and signature types. The pinned specification accepts an empty tree with any root, so the store and `verify-proof` check that case. |
| SHA-256, Ed25519, ML-DSA-44 (`tlog-crypto`) | **Trusted** | Equal seeds give equal keys in Rust and Go, and each side accepts the other's checkpoints. | The libraries: `sha2`, `ed25519-dalek`, and `fips204`, which has one maintainer and no outside audit. |
| Building proofs from tiles (`proofs.rs`) | **Tested** | The proven verifier checks each proof against the signed root before it is returned. For every size from 1 to 600, proofs equal those of a second, simpler prover. | That a proof is found whenever one exists. |
| Storage and crash recovery (`store.rs`) | **Tested** | `tlog-dst` stops log creation, and appends at every kind of tile boundary, after each system call: by process kill, and by power loss with every subset of unsynced file names. Full disks, I/O errors, torn writes, bit flips, old snapshots, wrong clocks, and failing signers have their own tests. 256 random histories mix them, and 32 use real signatures. Four planted bugs must be caught. | Physical power cuts. The store does not notice a disk that reports a sync it did not do; an audit or a witness does. A reader can see a checkpoint that a power loss then takes back. |
| Confinement to the log's folder (`fs.rs`) | **Tested** | `cap-std` opens every file and refuses links that lead out. | |
| Single writer | **Tested** | Folder lock, and a check for `fork`. | Network file systems. A copy of log and key on another machine. |
| Old copies of the log | **Tested** | When `tlog-publish` opens a log, every witness must sign its current tree. One that signed a larger tree refuses. | Entries that no witness has signed for. Without a witness, nothing notices. |
| Checking documents (`verify-proof`) | **Tested** | Tested code parses proofs and policies, proven code decides. Go's `torchwood` accepts the same proofs under the same policy in a live test. | That a result was unknown before, or its commitment the only one: a proof orders two log entries. Nothing holds if the publisher and all witnesses lie together. A document that is a pipe or a device is read until it ends. |
| Publishing (`tlog-publish`) | **Tested** | Every proof passes the reader's check before it is written. The real program is killed at 40 moments of a run, and each document still ends up logged once. `litewitness` cosigns in a live test. | The secret key is a file that only its owner can read. TLS is left to `rustls`. |
| Verus, Z3, `rustc` | **Trusted** | CI pins Verus and its compiler. | |

Out of scope: a web server, deleting old entries, Ed25519 cosignatures (`0x04`), and policies that need only some of the witnesses.
