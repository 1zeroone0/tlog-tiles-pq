use std::collections::HashMap;
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use serde::Deserialize;
use tlog_core::contract::{HashOracle, NoteError, PolicyAndWitnessContract};
use tlog_core::spec::{Hash32, KeyId, SignatureType, VerifierKey, ML_DSA_44_SIGNATURE_LEN};
use tlog_core::VerifiedTlogCore;
use tlog_crypto::{
    format_vkey, CheckpointSignerKey, CryptoError, Ed25519Key, HybridCheckpointSigner, MlDsa44Key,
    RealSignatureOracle, Sha256Oracle,
};

const GOLDEN_JSON: &str = include_str!("golden_torchwood_v0_11_0.json");

#[derive(Debug, Deserialize)]
struct KeyVector {
    role: String,
    name: String,
    sig_type: u8,
    seed_hex: String,
    public_key_hex: String,
    key_id_hex: String,
    vkey: String,
}

#[derive(Debug, Deserialize)]
struct CosigMessageVector {
    cosigner_name: String,
    key_id_hex: String,
    timestamp: u64,
    cosigned_subtree_hex: String,
}

#[derive(Debug, Deserialize)]
struct CheckpointVector {
    label: String,
    mode: String,
    origin: String,
    tree_size: u64,
    root_hash_hex: String,
    required_roles: Vec<String>,
    cosig_messages: Vec<CosigMessageVector>,
    signed_note: String,
}

#[derive(Debug, Deserialize)]
struct GoldenFile {
    torchwood_version: String,
    origin: String,
    keys: Vec<KeyVector>,
    checkpoints: Vec<CheckpointVector>,
}

fn decode_hex(s: &str) -> Vec<u8> {
    assert_eq!(s.len() % 2, 0, "hex string must have even length");
    let (pairs, rem) = s.as_bytes().as_chunks::<2>();
    assert!(rem.is_empty());
    let mut out = Vec::with_capacity(pairs.len());
    for &[hi_b, lo_b] in pairs {
        let hi = (hi_b as char).to_digit(16).expect("valid hex digit");
        let lo = (lo_b as char).to_digit(16).expect("valid hex digit");
        out.push(((hi << 4) | lo) as u8);
    }
    out
}

fn decode_hex32(s: &str) -> [u8; 32] {
    let v = decode_hex(s);
    v.try_into().expect("expected 32 bytes")
}

fn decode_hex4(s: &str) -> [u8; 4] {
    let v = decode_hex(s);
    v.try_into().expect("expected 4 bytes")
}

fn parse_golden() -> GoldenFile {
    serde_json::from_str(GOLDEN_JSON).expect("valid golden_torchwood_v0_11_0.json")
}

fn b64_decode_std(input: &str) -> Vec<u8> {
    let val = |b: u8| -> u8 {
        match b {
            b'A'..=b'Z' => b - b'A',
            b'a'..=b'z' => b - b'a' + 26,
            b'0'..=b'9' => b - b'0' + 52,
            b'+' => 62,
            b'/' => 63,
            _ => panic!("invalid base64 byte {b}"),
        }
    };
    let bytes = input.as_bytes();
    assert_eq!(bytes.len() % 4, 0);
    let (quads, rem) = bytes.as_chunks::<4>();
    assert!(rem.is_empty());
    let mut out = Vec::with_capacity(quads.len() * 3);
    for &[q0, q1, q2, q3] in quads {
        let a = val(q0);
        let b = val(q1);
        out.push((a << 2) | (b >> 4));
        if q2 != b'=' {
            let c = val(q2);
            out.push((b << 4) | (c >> 2));
            if q3 != b'=' {
                let d = val(q3);
                out.push((c << 6) | d);
            }
        }
    }
    out
}

fn b64_encode_std(bytes: &[u8]) -> String {
    const TABLE: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut out = Vec::with_capacity(bytes.len().div_ceil(3) * 4);
    let (chunks, rem) = bytes.as_chunks::<3>();
    for &[b0, b1, b2] in chunks {
        out.push(TABLE[usize::from(b0 >> 2)]);
        out.push(TABLE[usize::from(((b0 & 0x03) << 4) | (b1 >> 4))]);
        out.push(TABLE[usize::from(((b1 & 0x0F) << 2) | (b2 >> 6))]);
        out.push(TABLE[usize::from(b2 & 0x3F)]);
    }
    match rem {
        [] => {}
        [b0] => {
            out.push(TABLE[usize::from(b0 >> 2)]);
            out.push(TABLE[usize::from((b0 & 0x03) << 4)]);
            out.push(b'=');
            out.push(b'=');
        }
        [b0, b1] => {
            out.push(TABLE[usize::from(b0 >> 2)]);
            out.push(TABLE[usize::from(((b0 & 0x03) << 4) | (b1 >> 4))]);
            out.push(TABLE[usize::from((b1 & 0x0F) << 2)]);
            out.push(b'=');
        }
        _ => unreachable!(),
    }
    String::from_utf8(out).expect("base64 is ASCII")
}

/// Flips 1 bit in the cryptographic signature bytes (skipping the 4-byte key ID
/// and optional 8-byte timestamp prefix) of the signature line at `sig_line_idx`.
fn flip_sig_bit(note: &str, sig_line_idx: usize, byte_offset_from_end: usize) -> String {
    let (body, sigs_block) = note.split_once("\n\n").expect("note separator");
    let mut lines: Vec<String> = sigs_block
        .strip_suffix('\n')
        .expect("trailing lf")
        .split('\n')
        .map(ToOwned::to_owned)
        .collect();
    let line = &lines[sig_line_idx];
    let (prefix, b64) = line.rsplit_once(' ').expect("sig space separator");
    let mut raw = b64_decode_std(b64);
    let idx = raw.len() - 1 - byte_offset_from_end;
    raw[idx] ^= 0x01;
    lines[sig_line_idx] = format!("{prefix} {}", b64_encode_std(&raw));
    format!("{body}\n\n{}\n", lines.join("\n"))
}

#[test]
fn go_torchwood_vkeys_and_seed_derivation_match_rust() {
    let golden = parse_golden();
    assert_eq!(golden.torchwood_version, "v0.11.0");
    assert_eq!(golden.keys.len(), 3);

    for kv in &golden.keys {
        // 1. Parse Go-emitted vkey via Verus-verified core.
        let parsed = VerifiedTlogCore::parse_vkey(&Sha256Oracle, kv.vkey.as_bytes())
            .unwrap_or_else(|e| panic!("parse_vkey failed for {}: {e:?}", kv.role));
        assert_eq!(parsed.key_name, kv.name.as_bytes());
        assert_eq!(parsed.key_id, KeyId(decode_hex4(&kv.key_id_hex)));
        assert_eq!(parsed.public_key, decode_hex(&kv.public_key_hex));
        let expected_type = match kv.sig_type {
            0x01 => SignatureType::Ed25519,
            0x06 => SignatureType::MlDsa44CheckpointCosig,
            other => panic!("unexpected sig_type {other}"),
        };
        assert_eq!(parsed.sig_type, expected_type);

        // 2. format_vkey round-trip matches Go byte-for-byte.
        assert_eq!(format_vkey(&parsed), kv.vkey);

        // 3. Rust deterministic seed derivation produces the exact same PK, key_id, and vkey as Go!
        let seed = decode_hex32(&kv.seed_hex);
        match expected_type {
            SignatureType::Ed25519 => {
                let k = Ed25519Key::from_seed(kv.name.as_bytes().to_vec(), &seed)
                    .expect("Ed25519Key::from_seed");
                assert_eq!(k.verifier_key(), &parsed);
                assert_eq!(k.vkey(), kv.vkey);
            }
            SignatureType::MlDsa44CheckpointCosig => {
                let k = MlDsa44Key::from_seed(kv.name.as_bytes().to_vec(), &seed)
                    .expect("MlDsa44Key::from_seed");
                assert_eq!(k.verifier_key(), &parsed);
                assert_eq!(k.vkey(), kv.vkey);
            }
        }
    }
}

#[test]
fn go_torchwood_cosigned_subtree_bytes_and_checkpoints_verify() {
    let golden = parse_golden();
    let vkeys_by_role: HashMap<&str, VerifierKey> = golden
        .keys
        .iter()
        .map(|kv| {
            let vk = VerifiedTlogCore::parse_vkey(&Sha256Oracle, kv.vkey.as_bytes())
                .expect("valid golden vkey");
            (kv.role.as_str(), vk)
        })
        .collect();

    assert_eq!(golden.checkpoints.len(), 12);

    let mut seen_sizes = Vec::new();
    for cp in &golden.checkpoints {
        assert_eq!(cp.origin, golden.origin);
        let root_hash = Hash32(decode_hex32(&cp.root_hash_hex));
        seen_sizes.push(cp.tree_size);

        // 1. Exact byte-for-byte CosignedSubtree match against Go torchwood v0.11.0.
        assert!(
            !cp.cosig_messages.is_empty(),
            "{}: expected at least one 0x06 cosig message",
            cp.label
        );
        let required_vkeys: Vec<VerifierKey> = cp
            .required_roles
            .iter()
            .map(|r| vkeys_by_role[r.as_str()].clone())
            .collect();
        let mut min_ts = u64::MAX;
        for cm in &cp.cosig_messages {
            let expected_key_id = KeyId(decode_hex4(&cm.key_id_hex));
            assert!(
                required_vkeys.iter().any(|vk| {
                    vk.sig_type == SignatureType::MlDsa44CheckpointCosig
                        && vk.key_name == cm.cosigner_name.as_bytes()
                        && vk.key_id == expected_key_id
                }),
                "{}: cosig key_id {} not found in required 0x06 vkeys",
                cp.label,
                cm.key_id_hex
            );
            let rust_bytes = VerifiedTlogCore::encode_checkpoint_cosig_message(
                cm.cosigner_name.as_bytes(),
                cm.timestamp,
                cp.origin.as_bytes(),
                cp.tree_size,
                root_hash,
            )
            .unwrap_or_else(|e| {
                panic!(
                    "{}: encode_checkpoint_cosig_message failed: {e:?}",
                    cp.label
                )
            });
            let go_bytes = decode_hex(&cm.cosigned_subtree_hex);
            assert_eq!(
                rust_bytes, go_bytes,
                "{}: CosignedSubtree byte mismatch for cosigner {}",
                cp.label, cm.cosigner_name
            );
            min_ts = min_ts.min(cm.timestamp);
        }

        // 2. Full checkpoint note verification via VerifiedTlogCore + Sha256Oracle + RealSignatureOracle.
        let verified = VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            cp.signed_note.as_bytes(),
            cp.origin.as_bytes(),
            &required_vkeys,
        )
        .unwrap_or_else(|e| panic!("{}: verify_checkpoint_note failed: {e:?}", cp.label));

        assert_eq!(verified.origin(), cp.origin.as_bytes());
        assert_eq!(verified.tree_size(), cp.tree_size);
        assert_eq!(verified.root_hash(), root_hash);
        assert_eq!(verified.min_cosig_timestamp(), Some(min_ts));
    }

    for expected_size in [0u64, 1, 256, 70000] {
        assert!(
            seen_sizes.contains(&expected_size),
            "missing tree size {expected_size} in golden vectors"
        );
    }
}

#[test]
fn rust_signed_standalone_and_hybrid_checkpoints_roundtrip_and_determinism() {
    let origin = b"example.com/tlog-tiles-pq";
    let ed_key = || Ed25519Key::from_seed(origin.to_vec(), &[0x11; 32]).expect("ed key");
    let pq_key = MlDsa44Key::from_seed(origin.to_vec(), &[0x22; 32]).expect("pq key");
    let pq_witness =
        MlDsa44Key::from_seed(b"witness.example.com/pq-w2".to_vec(), &[0x33; 32]).expect("wit key");

    // Standalone 0x06 signer.
    let standalone = HybridCheckpointSigner::new(
        None,
        MlDsa44Key::from_seed(origin.to_vec(), &[0x22; 32]).unwrap(),
    )
    .expect("standalone signer");
    // Hybrid 0x01 + 0x06 signer.
    let hybrid = HybridCheckpointSigner::new(Some(ed_key()), pq_key).expect("hybrid signer");
    // Multi-signer (0x01 + 0x06 log + 0x06 witness).
    let multi = HybridCheckpointSigner::from_signers(vec![
        CheckpointSignerKey::Ed25519(ed_key()),
        CheckpointSignerKey::MlDsa44(MlDsa44Key::from_seed(origin.to_vec(), &[0x22; 32]).unwrap()),
        CheckpointSignerKey::MlDsa44(pq_witness),
    ])
    .expect("multi signer");

    let empty_root = Sha256Oracle.sha256(b"");
    let test_cases = [
        (0u64, empty_root, 1_735_689_600u64),
        (1u64, Sha256Oracle.sha256(b"\x00leaf-0"), 1_735_689_601u64),
        (
            256u64,
            Sha256Oracle.sha256(b"rust-root-256"),
            1_735_689_602u64,
        ),
        (
            70000u64,
            Sha256Oracle.sha256(b"rust-root-70000"),
            1_735_689_603u64,
        ),
    ];

    for (tree_size, root_hash, ts) in test_cases {
        for signer in [&standalone, &hybrid, &multi] {
            let note_a = signer
                .sign_checkpoint(origin, tree_size, root_hash, ts)
                .expect("sign_checkpoint a");
            let (note_b, vc_b) = signer
                .sign_checkpoint_verified(origin, tree_size, root_hash, ts)
                .expect("sign_checkpoint_verified b");
            assert_eq!(
                note_a, note_b,
                "deterministic signing must produce identical bytes"
            );
            assert_eq!(vc_b.origin(), origin);
            assert_eq!(vc_b.tree_size(), tree_size);
            assert_eq!(vc_b.root_hash(), root_hash);
            assert_eq!(vc_b.min_cosig_timestamp(), Some(ts));

            // Re-parse vkeys from canonical strings and re-verify independently.
            let reparsed_vkeys: Vec<VerifierKey> = signer
                .vkeys()
                .iter()
                .map(|s| VerifiedTlogCore::parse_vkey(&Sha256Oracle, s.as_bytes()).unwrap())
                .collect();
            let vc_re = VerifiedTlogCore::verify_checkpoint_note(
                &Sha256Oracle,
                &RealSignatureOracle,
                &note_a,
                origin,
                &reparsed_vkeys,
            )
            .expect("independent re-verification");
            assert_eq!(vc_re, vc_b);
        }
    }

    // Duplicate (key_name, key_id) self-collision must be rejected at construction.
    let dup_a = MlDsa44Key::from_seed(origin.to_vec(), &[0x55; 32]).unwrap();
    let dup_b = MlDsa44Key::from_seed(origin.to_vec(), &[0x55; 32]).unwrap();
    let err = HybridCheckpointSigner::from_signers(vec![
        CheckpointSignerKey::MlDsa44(dup_a),
        CheckpointSignerKey::MlDsa44(dup_b),
    ])
    .expect_err("duplicate key identity must fail");
    assert_eq!(err, CryptoError::DuplicateKeyIdentity);
}

#[test]
fn adversarial_rejections_bitflip_origin_zero_ts_extension_injection() {
    let golden = parse_golden();
    let vkeys_by_role: HashMap<&str, VerifierKey> = golden
        .keys
        .iter()
        .map(|kv| {
            let vk = VerifiedTlogCore::parse_vkey(&Sha256Oracle, kv.vkey.as_bytes()).unwrap();
            (kv.role.as_str(), vk)
        })
        .collect();

    // 1. 1-bit signature flip on Go standalone 0x06 and Go hybrid 0x01+0x06 checkpoints.
    let standalone_cp = golden
        .checkpoints
        .iter()
        .find(|c| c.mode == "standalone_0x06" && c.tree_size == 256)
        .expect("standalone size 256");
    let standalone_vkeys = vec![vkeys_by_role["mldsa44_log"].clone()];
    let flipped_pq = flip_sig_bit(&standalone_cp.signed_note, 0, 0);
    let err = VerifiedTlogCore::verify_checkpoint_note(
        &Sha256Oracle,
        &RealSignatureOracle,
        flipped_pq.as_bytes(),
        standalone_cp.origin.as_bytes(),
        &standalone_vkeys,
    )
    .expect_err("1-bit flip in 0x06 sig must be rejected");
    assert_eq!(err, NoteError::KnownKeySignatureInvalid);

    let hybrid_cp = golden
        .checkpoints
        .iter()
        .find(|c| c.mode == "hybrid_0x01_0x06" && c.tree_size == 70000)
        .expect("hybrid size 70000");
    let hybrid_vkeys = vec![
        vkeys_by_role["ed25519_log"].clone(),
        vkeys_by_role["mldsa44_log"].clone(),
    ];
    // Flip bit in Ed25519 signature (line 0).
    let flipped_hybrid_ed = flip_sig_bit(&hybrid_cp.signed_note, 0, 5);
    assert_eq!(
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            flipped_hybrid_ed.as_bytes(),
            hybrid_cp.origin.as_bytes(),
            &hybrid_vkeys,
        ),
        Err(NoteError::KnownKeySignatureInvalid)
    );
    // Flip bit in ML-DSA-44 signature (line 1).
    let flipped_hybrid_pq = flip_sig_bit(&hybrid_cp.signed_note, 1, 10);
    assert_eq!(
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            flipped_hybrid_pq.as_bytes(),
            hybrid_cp.origin.as_bytes(),
            &hybrid_vkeys,
        ),
        Err(NoteError::KnownKeySignatureInvalid)
    );

    // 2. Wrong origin is rejected.
    assert_eq!(
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            hybrid_cp.signed_note.as_bytes(),
            b"evil.example.com/other-log",
            &hybrid_vkeys,
        ),
        Err(NoteError::OriginMismatch)
    );

    // 3. timestamp == 0 is rejected by signer, cosig encoder, AND note verifier (even with valid ML-DSA-44 sig!).
    let origin = b"example.com/tlog-tiles-pq";
    let pq_key = MlDsa44Key::from_seed(origin.to_vec(), &[0x44; 32]).unwrap();
    let signer = HybridCheckpointSigner::new(
        None,
        MlDsa44Key::from_seed(origin.to_vec(), &[0x44; 32]).unwrap(),
    )
    .unwrap();
    let root = Sha256Oracle.sha256(b"zero-ts-test");
    assert_eq!(
        signer.sign_checkpoint(origin, 1, root, 0),
        Err(CryptoError::Note(NoteError::ZeroCosigTimestamp))
    );
    assert_eq!(
        VerifiedTlogCore::encode_checkpoint_cosig_message(origin, 0, origin, 1, root),
        Err(NoteError::ZeroCosigTimestamp)
    );

    // Manually forge a syntactically valid t=0 CosignedSubtree signature and verify tlog-core rejects it!
    let mut ts0_msg = Vec::new();
    ts0_msg.extend_from_slice(b"subtree/v1\n\0");
    ts0_msg.push(origin.len() as u8);
    ts0_msg.extend_from_slice(origin);
    ts0_msg.extend_from_slice(&0u64.to_be_bytes());
    ts0_msg.push(origin.len() as u8);
    ts0_msg.extend_from_slice(origin);
    ts0_msg.extend_from_slice(&0u64.to_be_bytes());
    ts0_msg.extend_from_slice(&1u64.to_be_bytes());
    ts0_msg.extend_from_slice(&root.0);
    let raw_sig = pq_key.sign_raw(&ts0_msg).expect("raw sign");
    assert_eq!(raw_sig.len(), ML_DSA_44_SIGNATURE_LEN);
    let mut id_ts_sig = Vec::with_capacity(4 + 8 + ML_DSA_44_SIGNATURE_LEN);
    id_ts_sig.extend_from_slice(&pq_key.key_id().0);
    id_ts_sig.extend_from_slice(&0u64.to_be_bytes());
    id_ts_sig.extend_from_slice(&raw_sig);
    let forged_ts0_note = format!(
        "{}\n1\n{}\n\n\u{2014} {} {}\n",
        std::str::from_utf8(origin).unwrap(),
        b64_encode_std(&root.0),
        std::str::from_utf8(origin).unwrap(),
        b64_encode_std(&id_ts_sig),
    );
    assert_eq!(
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            forged_ts0_note.as_bytes(),
            origin,
            std::slice::from_ref(pq_key.verifier_key()),
        ),
        Err(NoteError::ZeroCosigTimestamp)
    );

    // 4. Extension-line injection under 0x06-only is rejected!
    let (body, sigs) = standalone_cp
        .signed_note
        .split_once("\n\n")
        .expect("separator");
    let injected_note = format!("{body}\ninjected-unauthenticated-extension\n\n{sigs}");
    assert_eq!(
        VerifiedTlogCore::verify_checkpoint_note(
            &Sha256Oracle,
            &RealSignatureOracle,
            injected_note.as_bytes(),
            standalone_cp.origin.as_bytes(),
            &standalone_vkeys,
        ),
        Err(NoteError::UnauthenticatedExtensionLines)
    );
}

#[test]
#[ignore = "requires Go 1.27+ and filippo.io/torchwood module; run with `cargo test -p tlog-crypto -- --ignored`"]
fn rust_signed_hybrid_checkpoint_verifies_in_go_torchwood_v0_11_0() {
    let origin = "example.com/rust-to-go-pq";
    let ed_key = Ed25519Key::from_seed(origin.as_bytes().to_vec(), &[0x91; 32]).expect("ed key");
    let pq_key = MlDsa44Key::from_seed(origin.as_bytes().to_vec(), &[0x92; 32]).expect("pq key");
    let wit_key = MlDsa44Key::from_seed(b"witness.example.com/rust-w1".to_vec(), &[0x93; 32])
        .expect("witness key");

    let signer = HybridCheckpointSigner::from_signers(vec![
        CheckpointSignerKey::Ed25519(ed_key),
        CheckpointSignerKey::MlDsa44(pq_key),
        CheckpointSignerKey::MlDsa44(wit_key),
    ])
    .expect("hybrid+witness signer");

    let root_hash = Sha256Oracle.sha256(b"rust-to-go-tree-70000");
    let timestamp = 1_735_689_700u64;
    let signed_note = signer
        .sign_checkpoint(origin.as_bytes(), 70000, root_hash, timestamp)
        .expect("sign hybrid checkpoint in Rust");

    let go_mod_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../interop/torchwood-gen");
    let mut cmd = Command::new("go");
    cmd.arg("-C")
        .arg(&go_mod_dir)
        .arg("run")
        .arg(".")
        .arg("--verify-note")
        .arg("--origin")
        .arg(origin);
    for vkey in signer.vkeys() {
        cmd.arg("--vkey").arg(vkey);
    }
    let mut child = cmd
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn go torchwood-gen --verify-note");

    child
        .stdin
        .take()
        .expect("stdin")
        .write_all(&signed_note)
        .expect("write signed note to go stdin");

    let output = child.wait_with_output().expect("wait on go torchwood-gen");
    assert!(
        output.status.success(),
        "Go torchwood v0.11.0 failed to verify Rust-signed hybrid checkpoint!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let report: serde_json::Value =
        serde_json::from_slice(&output.stdout).expect("valid JSON report from torchwood-gen");
    assert_eq!(report["origin"], origin);
    assert_eq!(report["tree_size"], 70000);
    assert_eq!(report["signatures"].as_array().unwrap().len(), 3);

    // Also verify a standalone 0x06 empty-tree (size 0) checkpoint signed by Rust in Go torchwood v0.11.0.
    let standalone_pq = HybridCheckpointSigner::new(
        None,
        MlDsa44Key::from_seed(origin.as_bytes().to_vec(), &[0x94; 32]).unwrap(),
    )
    .expect("standalone pq signer");
    let empty_root = Sha256Oracle.sha256(b"");
    let empty_note = standalone_pq
        .sign_checkpoint(origin.as_bytes(), 0, empty_root, timestamp)
        .expect("sign empty standalone 0x06 checkpoint in Rust");
    let mut cmd2 = Command::new("go");
    cmd2.arg("-C")
        .arg(&go_mod_dir)
        .arg("run")
        .arg(".")
        .arg("--verify-note")
        .arg("--origin")
        .arg(origin);
    for vkey in standalone_pq.vkeys() {
        cmd2.arg("--vkey").arg(vkey);
    }
    let mut child2 = cmd2
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn go torchwood-gen --verify-note (size 0)");
    child2
        .stdin
        .take()
        .expect("stdin")
        .write_all(&empty_note)
        .expect("write empty note to go stdin");
    let output2 = child2.wait_with_output().expect("wait on go torchwood-gen");
    assert!(
        output2.status.success(),
        "Go torchwood v0.11.0 failed to verify Rust-signed standalone 0x06 size-0 checkpoint!\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&output2.stdout),
        String::from_utf8_lossy(&output2.stderr)
    );
    let report2: serde_json::Value =
        serde_json::from_slice(&output2.stdout).expect("valid JSON report from torchwood-gen");
    assert_eq!(report2["origin"], origin);
    assert_eq!(report2["tree_size"], 0);
    assert_eq!(report2["signatures"].as_array().unwrap().len(), 1);
    assert_eq!(report2["signatures"][0]["timestamp"], timestamp);
}
