use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use tlog_core::spec::{Hash32, VerifierKey, MAX_NOTE_BYTES};
use tlog_crypto::{
    Ed25519Key, HybridCheckpointSigner, MlDsa44Key, RealSignatureOracle, Sha256Oracle,
};
use tlog_store::{CheckpointSigner, LogStore, RealFs, StoreError};

const BIN: &str = env!("CARGO_BIN_EXE_verify-proof");
static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "verify-proof-cli-test-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct HybridStoreSigner {
    signer: HybridCheckpointSigner,
    vkeys: Vec<VerifierKey>,
}

impl HybridStoreSigner {
    fn new(ed25519: Option<Ed25519Key>, ml_dsa_44: MlDsa44Key) -> Self {
        let signer = HybridCheckpointSigner::new(ed25519, ml_dsa_44)
            .expect("construct HybridCheckpointSigner");
        let vkeys = signer.verifier_keys();
        Self { signer, vkeys }
    }

    fn vkey_strings(&self) -> Vec<String> {
        self.signer.vkeys()
    }
}

impl CheckpointSigner for HybridStoreSigner {
    fn sign_checkpoint(
        &mut self,
        origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
        timestamp_unix_s: u64,
    ) -> Result<Vec<u8>, StoreError> {
        self.signer
            .sign_checkpoint(origin, tree_size, root_hash, timestamp_unix_s)
            .map_err(|e| StoreError::SignerFailed(e.to_string()))
    }

    fn required_vkeys(&self) -> &[VerifierKey] {
        &self.vkeys
    }
}

fn run_cli(args: &[&str]) -> Output {
    Command::new(BIN)
        .args(args)
        .output()
        .expect("spawn verify-proof binary")
}

fn stdout_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn stderr_str(out: &Output) -> String {
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn log_store_end_to_end_checkpoint_inclusion_consistency_and_audit() {
    let tmp = TempDir::new("e2e");
    let log_root = tmp.path().join("log");
    let log_root_str = log_root.to_str().expect("utf8 log root").to_string();
    let origin = "example.com/verify-proof-e2e";

    let ed_key = Ed25519Key::from_seed(origin.as_bytes().to_vec(), &[0x11; 32]).expect("ed key");
    let pq_key = MlDsa44Key::from_seed(origin.as_bytes().to_vec(), &[0x22; 32]).expect("pq key");
    let store_signer = HybridStoreSigner::new(Some(ed_key), pq_key);
    let vkeys = store_signer.vkey_strings();
    assert_eq!(vkeys.len(), 2);

    let mut store = LogStore::open(
        RealFs::open_or_create(&log_root).expect("open RealFs capability"),
        Sha256Oracle,
        RealSignatureOracle,
        store_signer,
        log_root_str.clone(),
        origin.as_bytes().to_vec(),
        1_700_000_000,
    )
    .expect("open RealFs LogStore");
    assert_eq!(store.tree_size(), 0);

    // Append 0 -> 5 entries.
    let batch1: Vec<Vec<u8>> = (0..5).map(|i| format!("entry-{i}").into_bytes()).collect();
    let receipt_5 = store
        .append_batch(&batch1, 1_700_000_001)
        .expect("append 5 entries");
    assert_eq!(receipt_5.end_size, 5);

    let cp5_path = tmp.path().join("cp-5.txt");
    fs::write(&cp5_path, &receipt_5.checkpoint_bytes).expect("write cp-5");

    // Append 5 -> 260 entries (crosses the 256-entry C2SP tile boundary).
    let batch2: Vec<Vec<u8>> = (5..260)
        .map(|i| format!("entry-{i}").into_bytes())
        .collect();
    let receipt_260 = store
        .append_batch(&batch2, 1_700_000_002)
        .expect("append 255 entries");
    assert_eq!(receipt_260.end_size, 260);

    let cp260_path = tmp.path().join("cp-260.txt");
    fs::write(&cp260_path, &receipt_260.checkpoint_bytes).expect("write cp-260");

    let public_dir_str = store.public_dir().to_string();
    drop(store);

    let public_cp_path = Path::new(&public_dir_str).join("checkpoint");
    let public_cp_str = public_cp_path.to_str().expect("utf8 cp path");
    let cp5_str = cp5_path.to_str().expect("utf8 cp5 path");
    let cp260_str = cp260_path.to_str().expect("utf8 cp260 path");

    // 1. verify-proof checkpoint
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--checkpoint",
        public_cp_str,
    ]);
    assert!(
        out.status.success(),
        "checkpoint failed: stderr={}",
        stderr_str(&out)
    );
    let out_txt = stdout_str(&out);
    assert!(out_txt.contains("OK checkpoint"), "stdout={out_txt}");
    assert!(
        out_txt.contains(&format!("origin={origin}")),
        "stdout={out_txt}"
    );
    assert!(out_txt.contains("tree_size=260"), "stdout={out_txt}");
    assert!(
        out_txt.contains("min_cosig_ts=1700000002"),
        "stdout={out_txt}"
    );

    // 2. verify-proof inclusion for indices 0, 255, 256, 259
    for index in [0u64, 255, 256, 259] {
        let entry_path = tmp.path().join(format!("entry-{index}.bin"));
        fs::write(&entry_path, format!("entry-{index}")).expect("write entry file");
        let entry_str = entry_path.to_str().expect("utf8 entry path");
        let idx_str = index.to_string();

        let out = run_cli(&[
            "inclusion",
            "--origin",
            origin,
            "--vkey",
            &vkeys[0],
            "--vkey",
            &vkeys[1],
            "--checkpoint",
            cp260_str,
            "--tiles",
            &public_dir_str,
            "--index",
            &idx_str,
            "--entry",
            entry_str,
        ]);
        assert!(
            out.status.success(),
            "inclusion index={index} failed: stderr={}",
            stderr_str(&out)
        );
        let out_txt = stdout_str(&out);
        assert!(
            out_txt.contains(&format!("OK inclusion index={index} tree_size=260")),
            "stdout={out_txt}"
        );
    }

    // Historical inclusion proof against cp-5 after tile/0/000.p/5 was GC'd and replaced
    // by full tile/0/000 (C2SP full-tile fallback).
    assert!(
        !Path::new(&public_dir_str).join("tile/0/000.p/5").exists(),
        "partial tile 000.p/5 should be GC'd after full tile 000 publication"
    );
    assert!(Path::new(&public_dir_str).join("tile/0/000").exists());
    let entry_0_path = tmp.path().join("entry-0.bin");
    let out = run_cli(&[
        "inclusion",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--checkpoint",
        cp5_str,
        "--tiles",
        &public_dir_str,
        "--index",
        "0",
        "--entry",
        entry_0_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        out.status.success(),
        "historical inclusion against cp-5 via full-tile fallback failed: stderr={}",
        stderr_str(&out)
    );
    assert!(
        stdout_str(&out).contains("OK inclusion index=0 tree_size=5"),
        "stdout={}",
        stdout_str(&out)
    );

    // Tampered entry file must exit non-zero.
    let tampered_entry = tmp.path().join("tampered-entry.bin");
    fs::write(&tampered_entry, b"tampered-entry-256").expect("write tampered entry");
    let out = run_cli(&[
        "inclusion",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--checkpoint",
        cp260_str,
        "--tiles",
        &public_dir_str,
        "--index",
        "256",
        "--entry",
        tampered_entry.to_str().expect("utf8 path"),
    ]);
    assert!(!out.status.success(), "tampered entry must be rejected");
    assert!(
        !stderr_str(&out).is_empty(),
        "expected error message on stderr"
    );

    // 3. verify-proof consistency from size 5 -> 260
    let out = run_cli(&[
        "consistency",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--old",
        cp5_str,
        "--new",
        cp260_str,
        "--tiles",
        &public_dir_str,
    ]);
    assert!(
        out.status.success(),
        "consistency 5->260 failed: stderr={}",
        stderr_str(&out)
    );
    let out_txt = stdout_str(&out);
    assert!(
        out_txt.contains("OK consistency old_size=5 new_size=260"),
        "stdout={out_txt}"
    );

    // Conflicting equivocated checkpoint at equal size (260) must exit non-zero.
    let ed_key2 = Ed25519Key::from_seed(origin.as_bytes().to_vec(), &[0x11; 32]).expect("ed key");
    let pq_key2 = MlDsa44Key::from_seed(origin.as_bytes().to_vec(), &[0x22; 32]).expect("pq key");
    let equiv_signer =
        HybridCheckpointSigner::new(Some(ed_key2), pq_key2).expect("equivocation signer");
    let mut forged_root = receipt_260.root_hash;
    forged_root.0[0] ^= 0xff;
    let equiv_cp = equiv_signer
        .sign_checkpoint(origin.as_bytes(), 260, forged_root, 1_700_000_003)
        .expect("sign equivocated checkpoint");
    let equiv_path = tmp.path().join("cp-260-equiv.txt");
    fs::write(&equiv_path, &equiv_cp).expect("write equivocated checkpoint");

    let out = run_cli(&[
        "consistency",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--old",
        cp260_str,
        "--new",
        equiv_path.to_str().expect("utf8 equiv path"),
        "--tiles",
        &public_dir_str,
    ]);
    assert!(
        !out.status.success(),
        "equivocated checkpoint at equal size must be rejected"
    );
    assert!(
        !stderr_str(&out).is_empty(),
        "expected error message on stderr"
    );

    // 4. verify-proof audit-dir accepts both <root> (public/checkpoint) and <root>/public (checkpoint)
    for dir_arg in [log_root_str.as_str(), public_dir_str.as_str()] {
        let out = run_cli(&[
            "audit-dir",
            "--origin",
            origin,
            "--vkey",
            &vkeys[0],
            "--vkey",
            &vkeys[1],
            "--log-dir",
            dir_arg,
        ]);
        assert!(
            out.status.success(),
            "audit-dir '{dir_arg}' failed: stderr={}",
            stderr_str(&out)
        );
        let out_txt = stdout_str(&out);
        assert!(
            out_txt.contains("OK audit-dir tree_size=260 entries_checked=260 hash_tiles_checked=3"),
            "stdout={out_txt}"
        );
    }

    // 1-byte tampered tile must cause audit-dir to exit non-zero.
    let tile_l0 = Path::new(&public_dir_str).join("tile/0/000");
    let mut tile_bytes = fs::read(&tile_l0).expect("read tile/0/000");
    tile_bytes[0] ^= 0x01;
    fs::write(&tile_l0, &tile_bytes).expect("write tampered tile");

    let out = run_cli(&[
        "audit-dir",
        "--origin",
        origin,
        "--vkey",
        &vkeys[0],
        "--vkey",
        &vkeys[1],
        "--log-dir",
        &log_root_str,
    ]);
    assert!(
        !out.status.success(),
        "audit-dir must reject 1-byte tampered tile"
    );
    assert!(
        !stderr_str(&out).is_empty(),
        "expected error message on stderr"
    );
}

#[test]
fn oversized_checkpoint_is_refused_at_the_size_limit() {
    let tmp = TempDir::new("oversized");
    let path = tmp.path().join("checkpoint");
    let file = fs::File::create(&path).expect("create");
    file.set_len(MAX_NOTE_BYTES as u64 + 1).expect("set_len");

    let key = MlDsa44Key::from_seed(b"example.com/log".to_vec(), &[0x22; 32]).expect("key");
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        "example.com/log",
        "--vkey",
        &key.vkey(),
        "--checkpoint",
        path.to_str().expect("utf8 path"),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(
        stderr_str(&out).contains("longer than the 262144-byte limit"),
        "stderr={}",
        stderr_str(&out)
    );
}

#[test]
fn empty_log_checkpoint_must_carry_the_empty_root() {
    let tmp = TempDir::new("empty-root");
    let origin = "example.com/log";
    let key = MlDsa44Key::from_seed(origin.as_bytes().to_vec(), &[0x22; 32]).expect("key");
    let vkey = key.vkey();
    let signer = HybridCheckpointSigner::new(None, key).expect("signer");

    let verify = |name: &str, root: Hash32| {
        let note = signer
            .sign_checkpoint(origin.as_bytes(), 0, root, 1)
            .expect("sign");
        let path = tmp.path().join(name);
        fs::write(&path, note).expect("write checkpoint");
        run_cli(&[
            "checkpoint",
            "--origin",
            origin,
            "--vkey",
            &vkey,
            "--checkpoint",
            path.to_str().expect("utf8 path"),
        ])
    };

    let good = verify("good", Sha256Oracle::digest(&[]));
    assert!(good.status.success(), "stderr={}", stderr_str(&good));

    // The signature is genuine. Only the root is impossible for an empty log.
    let bad = verify("bad", Hash32([0x07; 32]));
    assert_eq!(bad.status.code(), Some(1), "stdout={}", stdout_str(&bad));
}

fn extract_json_string_after(doc: &str, anchor: &str, field: &str) -> String {
    let start = doc
        .find(anchor)
        .unwrap_or_else(|| panic!("anchor '{anchor}' not found in golden json"));
    let needle = format!("\"{field}\": \"");
    let rel = doc[start..]
        .find(&needle)
        .unwrap_or_else(|| panic!("field '{field}' not found after '{anchor}'"));
    let mut chars = doc[start + rel + needle.len()..].chars();
    let mut out = String::new();
    while let Some(c) = chars.next() {
        match c {
            '"' => return out,
            '\\' => {
                let esc = chars.next().expect("unterminated json escape");
                match esc {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    '/' => out.push('/'),
                    'n' => out.push('\n'),
                    'r' => out.push('\r'),
                    't' => out.push('\t'),
                    'b' => out.push('\x08'),
                    'f' => out.push('\x0c'),
                    'u' => {
                        let hex: String = (0..4)
                            .map(|_| chars.next().expect("truncated \\uXXXX escape"))
                            .collect();
                        let code = u32::from_str_radix(&hex, 16).expect("valid hex in \\uXXXX");
                        out.push(char::from_u32(code).expect("valid unicode scalar"));
                    }
                    other => panic!("unexpected json escape '\\{other}'"),
                }
            }
            other => out.push(other),
        }
    }
    panic!("unterminated json string for field '{field}' after '{anchor}'");
}

fn b64_decode_char(b: u8) -> u8 {
    match b {
        b'A'..=b'Z' => b - b'A',
        b'a'..=b'z' => b - b'a' + 26,
        b'0'..=b'9' => b - b'0' + 52,
        b'+' => 62,
        b'/' => 63,
        _ => panic!("unexpected base64 byte: {b}"),
    }
}

fn flip_one_bit_in_last_signature(note: &str) -> String {
    const B64_TABLE: &[u8; 64] =
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let prefix = "\u{2014} ";
    let line_start = note.rfind(prefix).expect("signature line in note");
    let after_prefix = line_start + prefix.len();
    let space_rel = note[after_prefix..]
        .find(' ')
        .expect("space between key name and base64 signature");
    let sig_start = after_prefix + space_rel + 1;
    let sig_end = note[sig_start..]
        .find('\n')
        .map_or(note.len(), |rel| sig_start + rel);
    assert!(
        sig_end - sig_start > 24,
        "signature base64 unexpectedly short"
    );

    // Offset 20 is aligned to a 4-char quantum past the 4-byte key ID and 8-byte timestamp,
    // so flipping bit 0 of this 6-bit symbol flips exactly 1 bit inside the raw signature bytes
    // while keeping the base64 encoding canonical.
    let flip_idx = sig_start + 20;
    let mut bytes = note.as_bytes().to_vec();
    let val = b64_decode_char(bytes[flip_idx]);
    bytes[flip_idx] = B64_TABLE[usize::from(val ^ 1)];
    String::from_utf8(bytes).expect("valid utf8 after base64 bit flip")
}

#[test]
fn torchwood_v0_11_0_golden_checkpoints() {
    let tmp = TempDir::new("torchwood");
    let golden_path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tlog-crypto/tests/golden_torchwood_v0_11_0.json");
    let golden = fs::read_to_string(&golden_path).expect("read golden_torchwood_v0_11_0.json");

    let origin = "example.com/tlog-tiles-pq";
    let ed_vkey = extract_json_string_after(&golden, "\"role\": \"ed25519_log\"", "vkey");
    let pq_vkey = extract_json_string_after(&golden, "\"role\": \"mldsa44_log\"", "vkey");
    let wit_vkey = extract_json_string_after(&golden, "\"role\": \"mldsa44_witness\"", "vkey");

    let standalone_note = extract_json_string_after(
        &golden,
        "\"label\": \"standalone_0x06_size_256\"",
        "signed_note",
    );
    let hybrid_note = extract_json_string_after(
        &golden,
        "\"label\": \"hybrid_0x01_0x06_size_256\"",
        "signed_note",
    );
    let witness_note = extract_json_string_after(
        &golden,
        "\"label\": \"hybrid_with_witness_size_256\"",
        "signed_note",
    );

    let standalone_path = tmp.path().join("standalone.cp");
    let hybrid_path = tmp.path().join("hybrid.cp");
    let witness_path = tmp.path().join("witness.cp");
    fs::write(&standalone_path, &standalone_note).expect("write standalone cp");
    fs::write(&hybrid_path, &hybrid_note).expect("write hybrid cp");
    fs::write(&witness_path, &witness_note).expect("write witness cp");

    // 1. Go-signed 0x06 standalone checkpoint exits 0.
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &pq_vkey,
        "--checkpoint",
        standalone_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        out.status.success(),
        "torchwood standalone 0x06 checkpoint failed: stderr={}",
        stderr_str(&out)
    );
    let out_txt = stdout_str(&out);
    assert!(out_txt.contains("OK checkpoint"), "stdout={out_txt}");
    assert!(out_txt.contains("tree_size=256"), "stdout={out_txt}");
    assert!(
        out_txt.contains("min_cosig_ts=1796875298"),
        "stdout={out_txt}"
    );

    // 2. Go-signed hybrid (0x01 + 0x06) checkpoint exits 0.
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &ed_vkey,
        "--vkey",
        &pq_vkey,
        "--checkpoint",
        hybrid_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        out.status.success(),
        "torchwood hybrid checkpoint failed: stderr={}",
        stderr_str(&out)
    );

    // 3. Go-signed hybrid + ML-DSA-44 witness checkpoint exits 0.
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &ed_vkey,
        "--vkey",
        &pq_vkey,
        "--vkey",
        &wit_vkey,
        "--checkpoint",
        witness_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        out.status.success(),
        "torchwood hybrid+witness checkpoint failed: stderr={}",
        stderr_str(&out)
    );

    // 4. Wrong --origin exits non-zero.
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        "wrong.example/tlog-tiles-pq",
        "--vkey",
        &pq_vkey,
        "--checkpoint",
        standalone_path.to_str().expect("utf8 path"),
    ]);
    assert!(!out.status.success(), "wrong origin must be rejected");
    assert!(
        !stderr_str(&out).is_empty(),
        "expected error message on stderr"
    );

    // 5. 1-bit flipped ML-DSA-44 signature exits non-zero (both standalone and hybrid).
    let flipped_standalone = flip_one_bit_in_last_signature(&standalone_note);
    let flipped_standalone_path = tmp.path().join("standalone-flipped.cp");
    fs::write(&flipped_standalone_path, &flipped_standalone).expect("write flipped standalone");
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &pq_vkey,
        "--checkpoint",
        flipped_standalone_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        !out.status.success(),
        "1-bit flipped standalone 0x06 signature must be rejected"
    );
    assert!(
        !stderr_str(&out).is_empty(),
        "expected error message on stderr"
    );

    let flipped_hybrid = flip_one_bit_in_last_signature(&hybrid_note);
    let flipped_hybrid_path = tmp.path().join("hybrid-flipped.cp");
    fs::write(&flipped_hybrid_path, &flipped_hybrid).expect("write flipped hybrid");
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        origin,
        "--vkey",
        &ed_vkey,
        "--vkey",
        &pq_vkey,
        "--checkpoint",
        flipped_hybrid_path.to_str().expect("utf8 path"),
    ]);
    assert!(
        !out.status.success(),
        "1-bit flipped hybrid 0x06 signature must be rejected"
    );
}

#[test]
fn cli_usage_and_argument_validation() {
    // --help and -h exit 0 with usage on stdout.
    for flag in ["--help", "-h"] {
        let out = run_cli(&[flag]);
        assert!(out.status.success(), "{flag} should exit 0");
        assert!(stdout_str(&out).contains("Usage:"), "stdout missing usage");
    }

    // Missing subcommand -> exit 2 with usage on stderr.
    let out = run_cli(&[]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("Usage:"));

    // Unknown subcommand -> exit 2.
    let out = run_cli(&["bogus"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("Usage:"));

    // Unknown flag -> exit 2.
    let out = run_cli(&["checkpoint", "--unknown", "foo"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("Usage:"));

    // A flag given twice, or without a value -> exit 2. Taking one of two origins would be a guess.
    let out = run_cli(&[
        "checkpoint",
        "--origin=a",
        "--origin=b",
        "--vkey=k",
        "--checkpoint=/nonexistent",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("duplicate flag --origin"));
    let out = run_cli(&["checkpoint", "--origin"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("missing value for --origin"));

    // Missing required --vkey -> exit 2.
    let out = run_cli(&[
        "checkpoint",
        "--origin",
        "example.com/log",
        "--checkpoint",
        "/nonexistent",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("--vkey"));

    // Invalid --index u64 -> exit 2.
    let out = run_cli(&[
        "inclusion",
        "--origin",
        "example.com/log",
        "--vkey",
        "dummy",
        "--checkpoint",
        "/nonexistent",
        "--tiles",
        "/nonexistent",
        "--index",
        "not-a-number",
        "--entry",
        "/nonexistent",
    ]);
    assert_eq!(out.status.code(), Some(2));
    assert!(stderr_str(&out).contains("--index"));
}
