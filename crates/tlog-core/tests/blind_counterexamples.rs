//! Blind counterexample & edge-case integration test suite for `tlog-core`.
//!
//! Written strictly from the locked specification (`spec.rs`, `contract.rs`) and
//! verbatim C2SP specifications (`tlog-tiles`, `signed-note`, `tlog-checkpoint`,
//! `tlog-cosignature`) without inspecting any implementation module.

use tlog_core::contract::{
    AppendError, HashOracle, MerkleContract, NoteError, PolicyAndWitnessContract, SignatureOracle,
    TileAndBundleContract, WitnessError,
};
use tlog_core::spec::{
    Frontier, Hash32, KeyId, SignatureType, TilePath, VerifiedCheckpoint, VerifierKey,
    COSIGNED_SUBTREE_LABEL, ED25519_PUBLIC_KEY_LEN, ED25519_SIGNATURE_LEN, MAX_ENTRY_BYTES,
    MAX_NOTE_BYTES, MAX_ORIGIN_OR_COSIGNER_NAME_BYTES, MAX_SIGNATURES, MAX_TILE_LEVEL_SYNTAX,
    MAX_TILE_LEVEL_U64, ML_DSA_44_PUBLIC_KEY_LEN, ML_DSA_44_SIGNATURE_LEN, SIG_TYPE_ED25519,
    SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, TILE_WIDTH,
};
use tlog_core::VerifiedTlogCore;
use vstd::prelude::Ghost;

// ===========================================================================
// Self-Contained Test-Only Oracles & Independent Reference Helpers (std-only)
// ===========================================================================

/// Self-contained FIPS 180-4 SHA-256 implementation for blind testing.
#[derive(Clone, Copy, Default)]
struct TestSha256;

impl TestSha256 {
    fn digest(data: &[u8]) -> [u8; 32] {
        const H_INIT: [u32; 8] = [
            0x6a09_e667,
            0xbb67_ae85,
            0x3c6e_f372,
            0xa54f_f53a,
            0x510e_527f,
            0x9b05_688c,
            0x1f83_d9ab,
            0x5be0_cd19,
        ];
        const K: [u32; 64] = [
            0x428a_2f98,
            0x7137_4491,
            0xb5c0_fbcf,
            0xe9b5_dba5,
            0x3956_c25b,
            0x59f1_11f1,
            0x923f_82a4,
            0xab1c_5ed5,
            0xd807_aa98,
            0x1283_5b01,
            0x2431_85be,
            0x550c_7dc3,
            0x72be_5d74,
            0x80de_b1fe,
            0x9bdc_06a7,
            0xc19b_f174,
            0xe49b_69c1,
            0xefbe_4786,
            0x0fc1_9dc6,
            0x240c_a1cc,
            0x2de9_2c6f,
            0x4a74_84aa,
            0x5cb0_a9dc,
            0x76f9_88da,
            0x983e_5152,
            0xa831_c66d,
            0xb003_27c8,
            0xbf59_7fc7,
            0xc6e0_0bf3,
            0xd5a7_9147,
            0x06ca_6351,
            0x1429_2967,
            0x27b7_0a85,
            0x2e1b_2138,
            0x4d2c_6dfc,
            0x5338_0d13,
            0x650a_7354,
            0x766a_0abb,
            0x81c2_c92e,
            0x9272_2c85,
            0xa2bf_e8a1,
            0xa81a_664b,
            0xc24b_8b70,
            0xc76c_51a3,
            0xd192_e819,
            0xd699_0624,
            0xf40e_3585,
            0x106a_a070,
            0x19a4_c116,
            0x1e37_6c08,
            0x2748_774c,
            0x34b0_bcb5,
            0x391c_0cb3,
            0x4ed8_aa4a,
            0x5b9c_ca4f,
            0x682e_6ff3,
            0x748f_82ee,
            0x78a5_636f,
            0x84c8_7814,
            0x8cc7_0208,
            0x90be_fffa,
            0xa450_6ceb,
            0xbef9_a3f7,
            0xc671_78f2,
        ];

        let mut h = H_INIT;
        let bit_len = (data.len() as u64).wrapping_mul(8);
        let mut padded = Vec::with_capacity(data.len() + 72);
        padded.extend_from_slice(data);
        padded.push(0x80);
        while padded.len() % 64 != 56 {
            padded.push(0);
        }
        padded.extend_from_slice(&bit_len.to_be_bytes());

        for chunk in padded.as_chunks::<64>().0 {
            let mut w = [0u32; 64];
            for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
                w[i] = u32::from_be_bytes(*word);
            }
            for i in 16..64 {
                let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
                let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
                w[i] = w[i - 16]
                    .wrapping_add(s0)
                    .wrapping_add(w[i - 7])
                    .wrapping_add(s1);
            }

            let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
            for (&k_i, &w_i) in K.iter().zip(w.iter()) {
                let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
                let ch = (e & f) ^ ((!e) & g);
                let temp1 = hh
                    .wrapping_add(s1)
                    .wrapping_add(ch)
                    .wrapping_add(k_i)
                    .wrapping_add(w_i);
                let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
                let maj = (a & b) ^ (a & c) ^ (b & c);
                let temp2 = s0.wrapping_add(maj);

                hh = g;
                g = f;
                f = e;
                e = d.wrapping_add(temp1);
                d = c;
                c = b;
                b = a;
                a = temp1.wrapping_add(temp2);
            }

            h[0] = h[0].wrapping_add(a);
            h[1] = h[1].wrapping_add(b);
            h[2] = h[2].wrapping_add(c);
            h[3] = h[3].wrapping_add(d);
            h[4] = h[4].wrapping_add(e);
            h[5] = h[5].wrapping_add(f);
            h[6] = h[6].wrapping_add(g);
            h[7] = h[7].wrapping_add(hh);
        }

        let mut out = [0u8; 32];
        for (i, word) in h.iter().enumerate() {
            out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
        }
        out
    }
}

impl HashOracle for TestSha256 {
    fn sha256(&self, data: &[u8]) -> Hash32 {
        Hash32(Self::digest(data))
    }
}

/// Deterministic SHA-256-backed mock signature oracle sensitive to every byte of
/// `(sig_type, public_key, message, raw_signature)`.
#[derive(Clone, Copy, Default)]
struct MockSigOracle;

impl MockSigOracle {
    fn sign(sig_type: SignatureType, public_key: &[u8], message: &[u8]) -> Vec<u8> {
        let (type_byte, sig_len) = match sig_type {
            SignatureType::Ed25519 => (SIG_TYPE_ED25519, ED25519_SIGNATURE_LEN),
            SignatureType::MlDsa44CheckpointCosig => {
                (SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, ML_DSA_44_SIGNATURE_LEN)
            }
        };
        let mut preimage = Vec::with_capacity(32 + public_key.len() + message.len());
        preimage.extend_from_slice(b"mock-sig-oracle/v1\0");
        preimage.push(type_byte);
        preimage.extend_from_slice(&(public_key.len() as u64).to_be_bytes());
        preimage.extend_from_slice(public_key);
        preimage.extend_from_slice(&(message.len() as u64).to_be_bytes());
        preimage.extend_from_slice(message);
        let tag = TestSha256::digest(&preimage);

        let mut sig = vec![0u8; sig_len];
        for (i, byte) in sig.iter_mut().enumerate() {
            *byte = tag[i % 32] ^ ((i as u8).wrapping_mul(31));
        }
        sig
    }
}

impl SignatureOracle for MockSigOracle {
    fn verify_signature(
        &self,
        sig_type: SignatureType,
        public_key: &[u8],
        message: &[u8],
        raw_signature: &[u8],
    ) -> bool {
        let expected_pk_len = match sig_type {
            SignatureType::Ed25519 => ED25519_PUBLIC_KEY_LEN,
            SignatureType::MlDsa44CheckpointCosig => ML_DSA_44_PUBLIC_KEY_LEN,
        };
        if public_key.len() != expected_pk_len {
            return false;
        }
        let expected = Self::sign(sig_type, public_key, message);
        raw_signature == expected.as_slice()
    }
}

const B64_ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn b64_encode(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as usize;
        match chunk.len() {
            3 => {
                let b1 = chunk[1] as usize;
                let b2 = chunk[2] as usize;
                out.push(B64_ALPHABET[b0 >> 2]);
                out.push(B64_ALPHABET[((b0 & 0x03) << 4) | (b1 >> 4)]);
                out.push(B64_ALPHABET[((b1 & 0x0f) << 2) | (b2 >> 6)]);
                out.push(B64_ALPHABET[b2 & 0x3f]);
            }
            2 => {
                let b1 = chunk[1] as usize;
                out.push(B64_ALPHABET[b0 >> 2]);
                out.push(B64_ALPHABET[((b0 & 0x03) << 4) | (b1 >> 4)]);
                out.push(B64_ALPHABET[(b1 & 0x0f) << 2]);
                out.push(b'=');
            }
            1 => {
                out.push(B64_ALPHABET[b0 >> 2]);
                out.push(B64_ALPHABET[(b0 & 0x03) << 4]);
                out.push(b'=');
                out.push(b'=');
            }
            _ => unreachable!(),
        }
    }
    out
}

/// Flips the lowest unused trailing bit before `=` / `==` padding in canonical Base64,
/// yielding a non-canonical RFC 4648 §3.5 encoding of the exact same byte sequence.
fn corrupt_b64_trailing_bits(canonical: &[u8]) -> Vec<u8> {
    let mut out = canonical.to_vec();
    let pad_count = out.iter().rev().take_while(|&&b| b == b'=').count();
    assert!(
        pad_count == 1 || pad_count == 2,
        "expected padded Base64 to have unused trailing bits"
    );
    let idx = out.len() - pad_count - 1;
    let val = B64_ALPHABET
        .iter()
        .position(|&c| c == out[idx])
        .expect("valid base64 char");
    let non_canonical_val = val ^ 1;
    assert_ne!(non_canonical_val, val);
    out[idx] = B64_ALPHABET[non_canonical_val];
    out
}

fn hex_lower(bytes: &[u8]) -> Vec<u8> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = Vec::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX[(b >> 4) as usize]);
        out.push(HEX[(b & 0x0f) as usize]);
    }
    out
}

fn decode_hex_32(hex: &str) -> [u8; 32] {
    assert_eq!(hex.len(), 64);
    let mut out = [0u8; 32];
    let bytes = hex.as_bytes();
    for (i, slot) in out.iter_mut().enumerate() {
        let hi = (bytes[2 * i] as char).to_digit(16).unwrap() as u8;
        let lo = (bytes[2 * i + 1] as char).to_digit(16).unwrap() as u8;
        *slot = (hi << 4) | lo;
    }
    out
}

// ---------------------------------------------------------------------------
// Independent RFC 6962 / RFC 9162 Reference Prover
// ---------------------------------------------------------------------------

fn ref_empty_root() -> Hash32 {
    Hash32(TestSha256::digest(b""))
}

fn ref_leaf_hash(entry: &[u8]) -> Hash32 {
    let mut buf = Vec::with_capacity(1 + entry.len());
    buf.push(0x00);
    buf.extend_from_slice(entry);
    Hash32(TestSha256::digest(&buf))
}

fn ref_node_hash(left: Hash32, right: Hash32) -> Hash32 {
    let mut buf = [0u8; 65];
    buf[0] = 0x01;
    buf[1..33].copy_from_slice(&left.0);
    buf[33..65].copy_from_slice(&right.0);
    Hash32(TestSha256::digest(&buf))
}

fn ref_lp2(n: usize) -> usize {
    assert!(n >= 2);
    1usize << (usize::BITS - 1 - (n - 1).leading_zeros())
}

fn ref_mth(leaves: &[Hash32]) -> Hash32 {
    match leaves.len() {
        0 => ref_empty_root(),
        1 => leaves[0],
        n => {
            let k = ref_lp2(n);
            ref_node_hash(ref_mth(&leaves[..k]), ref_mth(&leaves[k..]))
        }
    }
}

fn ref_incl_path(leaves: &[Hash32], index: usize) -> Vec<Hash32> {
    assert!(index < leaves.len());
    if leaves.len() == 1 {
        return Vec::new();
    }
    let k = ref_lp2(leaves.len());
    if index < k {
        let mut p = ref_incl_path(&leaves[..k], index);
        p.push(ref_mth(&leaves[k..]));
        p
    } else {
        let mut p = ref_incl_path(&leaves[k..], index - k);
        p.push(ref_mth(&leaves[..k]));
        p
    }
}

fn ref_cons_subproof(leaves: &[Hash32], m: usize, is_complete_old: bool) -> Vec<Hash32> {
    let n = leaves.len();
    assert!(m > 0 && m <= n);
    if m == n {
        if is_complete_old {
            Vec::new()
        } else {
            vec![ref_mth(leaves)]
        }
    } else {
        let k = ref_lp2(n);
        if m <= k {
            let mut p = ref_cons_subproof(&leaves[..k], m, is_complete_old);
            p.push(ref_mth(&leaves[k..]));
            p
        } else {
            let mut p = ref_cons_subproof(&leaves[k..], m - k, false);
            p.push(ref_mth(&leaves[..k]));
            p
        }
    }
}

fn ref_cons_proof(leaves: &[Hash32], old_size: usize) -> Vec<Hash32> {
    ref_cons_subproof(leaves, old_size, true)
}

fn make_test_leaves(count: usize) -> Vec<Hash32> {
    (0..count)
        .map(|i| {
            let entry = format!("entry-{i}");
            ref_leaf_hash(entry.as_bytes())
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Independent C2SP Key, Checkpoint & Note Builders
// ---------------------------------------------------------------------------

fn ref_key_id(key_name: &[u8], sig_type_byte: u8, public_key: &[u8]) -> KeyId {
    let mut preimage = Vec::with_capacity(key_name.len() + 2 + public_key.len());
    preimage.extend_from_slice(key_name);
    preimage.push(0x0a);
    preimage.push(sig_type_byte);
    preimage.extend_from_slice(public_key);
    let d = TestSha256::digest(&preimage);
    KeyId([d[0], d[1], d[2], d[3]])
}

fn build_vkey_string(key_name: &[u8], key_id: KeyId, sig_type_byte: u8, pk: &[u8]) -> Vec<u8> {
    let mut raw_key = Vec::with_capacity(1 + pk.len());
    raw_key.push(sig_type_byte);
    raw_key.extend_from_slice(pk);
    let mut out = Vec::new();
    out.extend_from_slice(key_name);
    out.push(b'+');
    out.extend_from_slice(&hex_lower(&key_id.0));
    out.push(b'+');
    out.extend_from_slice(&b64_encode(&raw_key));
    out
}

fn make_ed25519_vkey(key_name: &[u8], seed: u8) -> VerifierKey {
    let mut pk = vec![0u8; ED25519_PUBLIC_KEY_LEN];
    for (i, b) in pk.iter_mut().enumerate() {
        *b = seed.wrapping_add(i as u8).wrapping_mul(17);
    }
    let key_id = ref_key_id(key_name, SIG_TYPE_ED25519, &pk);
    let raw = build_vkey_string(key_name, key_id, SIG_TYPE_ED25519, &pk);
    VerifiedTlogCore::parse_vkey(&TestSha256, &raw).expect("valid test Ed25519 vkey")
}

fn make_mldsa44_vkey(key_name: &[u8], seed: u8) -> VerifierKey {
    let mut pk = vec![0u8; ML_DSA_44_PUBLIC_KEY_LEN];
    for (i, b) in pk.iter_mut().enumerate() {
        *b = seed.wrapping_add((i & 0xff) as u8) ^ ((i >> 8) as u8).wrapping_mul(29);
    }
    let key_id = ref_key_id(key_name, SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, &pk);
    let raw = build_vkey_string(key_name, key_id, SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, &pk);
    VerifiedTlogCore::parse_vkey(&TestSha256, &raw).expect("valid test ML-DSA-44 vkey")
}

fn build_checkpoint_body(
    origin: &[u8],
    tree_size: u64,
    root_hash: Hash32,
    extension_lines: &[&[u8]],
) -> Vec<u8> {
    let mut body = Vec::new();
    body.extend_from_slice(origin);
    body.push(b'\n');
    body.extend_from_slice(tree_size.to_string().as_bytes());
    body.push(b'\n');
    body.extend_from_slice(&b64_encode(&root_hash.0));
    body.push(b'\n');
    for ext in extension_lines {
        body.extend_from_slice(ext);
        body.push(b'\n');
    }
    body
}

fn build_sig_line(key_name: &[u8], key_id: KeyId, payload: &[u8]) -> Vec<u8> {
    let mut raw = Vec::with_capacity(4 + payload.len());
    raw.extend_from_slice(&key_id.0);
    raw.extend_from_slice(payload);
    let mut line = Vec::new();
    line.extend_from_slice(&[0xE2, 0x80, 0x94, 0x20]); // "— "
    line.extend_from_slice(key_name);
    line.push(b' ');
    line.extend_from_slice(&b64_encode(&raw));
    line.push(b'\n');
    line
}

fn sign_ed25519_line(vk: &VerifierKey, body: &[u8]) -> Vec<u8> {
    let sig = MockSigOracle::sign(SignatureType::Ed25519, &vk.public_key, body);
    build_sig_line(&vk.key_name, vk.key_id, &sig)
}

fn ref_cosigned_subtree_bytes(
    cosigner_name: &[u8],
    timestamp: u64,
    log_origin: &[u8],
    tree_size: u64,
    root_hash: Hash32,
) -> Vec<u8> {
    let mut msg = Vec::new();
    msg.extend_from_slice(&COSIGNED_SUBTREE_LABEL);
    msg.push(cosigner_name.len() as u8);
    msg.extend_from_slice(cosigner_name);
    msg.extend_from_slice(&timestamp.to_be_bytes());
    msg.push(log_origin.len() as u8);
    msg.extend_from_slice(log_origin);
    msg.extend_from_slice(&0u64.to_be_bytes());
    msg.extend_from_slice(&tree_size.to_be_bytes());
    msg.extend_from_slice(&root_hash.0);
    msg
}

fn sign_mldsa44_line(
    vk: &VerifierKey,
    timestamp: u64,
    origin: &[u8],
    tree_size: u64,
    root_hash: Hash32,
) -> Vec<u8> {
    let msg = ref_cosigned_subtree_bytes(&vk.key_name, timestamp, origin, tree_size, root_hash);
    let raw_sig = MockSigOracle::sign(SignatureType::MlDsa44CheckpointCosig, &vk.public_key, &msg);
    let mut payload = Vec::with_capacity(8 + ML_DSA_44_SIGNATURE_LEN);
    payload.extend_from_slice(&timestamp.to_be_bytes());
    payload.extend_from_slice(&raw_sig);
    build_sig_line(&vk.key_name, vk.key_id, &payload)
}

fn assemble_note(body: &[u8], sig_lines: &[Vec<u8>]) -> Vec<u8> {
    let mut note = Vec::new();
    note.extend_from_slice(body);
    note.push(b'\n');
    for line in sig_lines {
        note.extend_from_slice(line);
    }
    note
}

fn make_verified_checkpoint(
    origin: &[u8],
    tree_size: u64,
    root_hash: Hash32,
    vk: &VerifierKey,
) -> VerifiedCheckpoint<TestSha256, MockSigOracle> {
    let body = build_checkpoint_body(origin, tree_size, root_hash, &[]);
    let sig_line = match vk.sig_type {
        SignatureType::Ed25519 => sign_ed25519_line(vk, &body),
        SignatureType::MlDsa44CheckpointCosig => {
            sign_mldsa44_line(vk, 1_700_000_001, origin, tree_size, root_hash)
        }
    };
    let note = assemble_note(&body, &[sig_line]);
    VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note,
        origin,
        std::slice::from_ref(vk),
    )
    .expect("honest checkpoint must verify")
}

// ===========================================================================
// 1. RFC 6962 / Merkle (`MerkleContract`)
// ===========================================================================

#[test]
fn sha256_oracle_and_witness_init_empty_tree_root() {
    let expected_empty =
        decode_hex_32("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    let expected_abc =
        decode_hex_32("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");

    assert_eq!(TestSha256.sha256(b""), Hash32(expected_empty));
    assert_eq!(TestSha256.sha256(b"abc"), Hash32(expected_abc));

    let vk = make_ed25519_vkey(b"example.com/log", 1);
    let state = VerifiedTlogCore::witness_init(
        &TestSha256,
        &MockSigOracle,
        b"example.com/log",
        std::slice::from_ref(&vk),
    );
    assert_eq!(state.origin(), b"example.com/log");
    assert_eq!(state.required_vkeys(), std::slice::from_ref(&vk));
    assert_eq!(state.last_tree_size(), 0);
    assert_eq!(state.last_root_hash(), Hash32(expected_empty));
}

#[test]
fn leaf_hash_prefix_domain_separation_and_entry_size_bounds() {
    // Empty leaf: SHA-256(0x00) != SHA-256("")
    let empty_leaf = VerifiedTlogCore::leaf_hash(&TestSha256, b"").expect("empty leaf accepted");
    assert_eq!(empty_leaf, ref_leaf_hash(b""));
    assert_ne!(empty_leaf, ref_empty_root());

    // Leaf vs interior node domain separation (0x00 vs 0x01) even for 64-byte payload.
    let a = ref_leaf_hash(b"left");
    let b = ref_leaf_hash(b"right");
    let mut sixty_four = [0u8; 64];
    sixty_four[..32].copy_from_slice(&a.0);
    sixty_four[32..].copy_from_slice(&b.0);
    let leaf_of_64 =
        VerifiedTlogCore::leaf_hash(&TestSha256, &sixty_four).expect("64B leaf accepted");
    assert_eq!(leaf_of_64, ref_leaf_hash(&sixty_four));
    assert_ne!(leaf_of_64, ref_node_hash(a, b));

    // Exact u16::MAX (65,535 bytes) accepted.
    let max_entry = vec![0xABu8; MAX_ENTRY_BYTES];
    let max_hash =
        VerifiedTlogCore::leaf_hash(&TestSha256, &max_entry).expect("65,535-byte leaf accepted");
    assert_eq!(max_hash, ref_leaf_hash(&max_entry));

    // 65,536 bytes MUST return Err(AppendError::EntryTooLarge).
    let oversized = vec![0xABu8; MAX_ENTRY_BYTES + 1];
    assert_eq!(
        VerifiedTlogCore::leaf_hash(&TestSha256, &oversized),
        Err(AppendError::EntryTooLarge)
    );
}

#[test]
fn inclusion_proofs_across_boundary_sizes_and_adversarial_mutations() {
    let sizes: &[usize] = &[
        1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 32, 33, 64, 255, 256, 257,
    ];
    let all_leaves = make_test_leaves(257);

    // Empty tree must always reject.
    assert!(VerifiedTlogCore::verify_inclusion(
        &TestSha256,
        0,
        0,
        all_leaves[0],
        &[],
        ref_empty_root(),
    )
    .is_err());

    for &size in sizes {
        let leaves = &all_leaves[..size];
        let root = ref_mth(leaves);

        // Out-of-bounds index must reject.
        assert!(VerifiedTlogCore::verify_inclusion(
            &TestSha256,
            size as u64,
            size as u64,
            all_leaves[0],
            &[],
            root,
        )
        .is_err());

        // Check every index for small sizes and rich boundary/interior indices for larger sizes.
        let indices: Vec<usize> = if size <= 17 {
            (0..size).collect()
        } else {
            let mut idxs = vec![0, 1, 2, size / 2 - 1, size / 2, size - 2, size - 1];
            idxs.sort_unstable();
            idxs.dedup();
            idxs
        };

        for idx in indices {
            let leaf = leaves[idx];
            let proof = ref_incl_path(leaves, idx);

            // 1. Honest proof must pass.
            assert!(
                VerifiedTlogCore::verify_inclusion(
                    &TestSha256,
                    idx as u64,
                    size as u64,
                    leaf,
                    &proof,
                    root,
                )
                .is_ok(),
                "honest inclusion failed at size={size}, idx={idx}"
            );

            // 2. Tampered leaf hash must fail.
            let mut bad_leaf = leaf;
            bad_leaf.0[0] ^= 0x01;
            assert!(VerifiedTlogCore::verify_inclusion(
                &TestSha256,
                idx as u64,
                size as u64,
                bad_leaf,
                &proof,
                root,
            )
            .is_err());

            // 3. Tampered root must fail.
            let mut bad_root = root;
            bad_root.0[31] ^= 0x80;
            assert!(VerifiedTlogCore::verify_inclusion(
                &TestSha256,
                idx as u64,
                size as u64,
                leaf,
                &proof,
                bad_root,
            )
            .is_err());

            // 4. Extra trailing hash must fail.
            let mut extra = proof.clone();
            extra.push(Hash32([0x55; 32]));
            assert!(VerifiedTlogCore::verify_inclusion(
                &TestSha256,
                idx as u64,
                size as u64,
                leaf,
                &extra,
                root,
            )
            .is_err());

            // 5. Truncated proof & tampered sibling must fail when proof is non-empty.
            if !proof.is_empty() {
                assert!(VerifiedTlogCore::verify_inclusion(
                    &TestSha256,
                    idx as u64,
                    size as u64,
                    leaf,
                    &proof[..proof.len() - 1],
                    root,
                )
                .is_err());

                for pos in 0..proof.len() {
                    let mut bad_proof = proof.clone();
                    bad_proof[pos].0[pos % 32] ^= 0x04;
                    assert!(VerifiedTlogCore::verify_inclusion(
                        &TestSha256,
                        idx as u64,
                        size as u64,
                        leaf,
                        &bad_proof,
                        root,
                    )
                    .is_err());
                }
            }
        }
    }
}

#[test]
fn consistency_proofs_across_boundary_sizes_and_adversarial_mutations() {
    let sizes: &[usize] = &[
        1, 2, 3, 4, 5, 6, 7, 8, 9, 15, 16, 17, 32, 33, 64, 255, 256, 257,
    ];
    let all_leaves = make_test_leaves(257);

    // old_size == 0 must always reject (both 0 -> 0 and 0 -> n).
    assert!(VerifiedTlogCore::verify_consistency(
        &TestSha256,
        0,
        0,
        ref_empty_root(),
        ref_empty_root(),
        &[],
    )
    .is_err());
    assert!(VerifiedTlogCore::verify_consistency(
        &TestSha256,
        0,
        1,
        ref_empty_root(),
        ref_mth(&all_leaves[..1]),
        &[],
    )
    .is_err());

    for (i, &old_size) in sizes.iter().enumerate() {
        let old_root = ref_mth(&all_leaves[..old_size]);

        // old_size == new_size with empty proof accepted; non-empty proof rejected; mismatched root rejected.
        assert!(VerifiedTlogCore::verify_consistency(
            &TestSha256,
            old_size as u64,
            old_size as u64,
            old_root,
            old_root,
            &[],
        )
        .is_ok());
        assert!(VerifiedTlogCore::verify_consistency(
            &TestSha256,
            old_size as u64,
            old_size as u64,
            old_root,
            old_root,
            &[old_root],
        )
        .is_err());
        let mut flipped_old = old_root;
        flipped_old.0[0] ^= 0x01;
        assert!(VerifiedTlogCore::verify_consistency(
            &TestSha256,
            old_size as u64,
            old_size as u64,
            old_root,
            flipped_old,
            &[],
        )
        .is_err());

        for &new_size in &sizes[i + 1..] {
            let new_leaves = &all_leaves[..new_size];
            let new_root = ref_mth(new_leaves);
            let proof = ref_cons_proof(new_leaves, old_size);

            // Reversed range old_size > new_size must reject.
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                new_size as u64,
                old_size as u64,
                new_root,
                old_root,
                &proof,
            )
            .is_err());

            // Honest consistency proof must pass.
            assert!(
                VerifiedTlogCore::verify_consistency(
                    &TestSha256,
                    old_size as u64,
                    new_size as u64,
                    old_root,
                    new_root,
                    &proof,
                )
                .is_ok(),
                "honest consistency failed for {old_size} -> {new_size}"
            );

            // Truncated proof must fail.
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                old_size as u64,
                new_size as u64,
                old_root,
                new_root,
                &proof[..proof.len() - 1],
            )
            .is_err());

            // Extra trailing hash must fail.
            let mut extra = proof.clone();
            extra.push(Hash32([0x99; 32]));
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                old_size as u64,
                new_size as u64,
                old_root,
                new_root,
                &extra,
            )
            .is_err());

            // Tampered proof node must fail.
            let mut bad_proof = proof.clone();
            bad_proof[0].0[0] ^= 0x10;
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                old_size as u64,
                new_size as u64,
                old_root,
                new_root,
                &bad_proof,
            )
            .is_err());

            // Tampered old root or new root must fail.
            let mut bad_new = new_root;
            bad_new.0[15] ^= 0x02;
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                old_size as u64,
                new_size as u64,
                flipped_old,
                new_root,
                &proof,
            )
            .is_err());
            assert!(VerifiedTlogCore::verify_consistency(
                &TestSha256,
                old_size as u64,
                new_size as u64,
                old_root,
                bad_new,
                &proof,
            )
            .is_err());
        }
    }
}

#[test]
fn frontier_append_matches_recursive_rfc6962_for_sizes_1_through_260_and_size_7_fold() {
    let leaves = make_test_leaves(260);
    let mut frontier = Frontier {
        tree_size: 0,
        hashes: Vec::new(),
    };

    for (i, &leaf) in leaves.iter().enumerate() {
        let size = i + 1;
        let root = VerifiedTlogCore::frontier_append(
            &TestSha256,
            &mut frontier,
            leaf,
            Ghost::assume_new(),
        )
        .expect("append below u64::MAX must succeed");

        let expected_root = ref_mth(&leaves[..size]);
        assert_eq!(frontier.tree_size, size as u64);
        assert_eq!(frontier.hashes.len(), size.count_ones() as usize);
        assert_eq!(root, expected_root, "root mismatch at size={size}");

        // Explicit check at size 7 where right-to-left vs left-to-right fold diverges!
        if size == 7 {
            let p4 = ref_mth(&leaves[0..4]);
            let p2 = ref_mth(&leaves[4..6]);
            let p1 = leaves[6];
            assert_eq!(frontier.hashes.as_slice(), &[p4, p2, p1]);
            let right_fold = ref_node_hash(p4, ref_node_hash(p2, p1));
            let wrong_left_fold = ref_node_hash(ref_node_hash(p4, p2), p1);
            assert_ne!(right_fold, wrong_left_fold);
            assert_eq!(root, right_fold);
        }
    }
}

#[test]
fn frontier_append_at_u64_max_returns_overflow_and_preserves_frontier() {
    let peaks: Vec<Hash32> = (0u8..64).map(|i| Hash32([i; 32])).collect();
    let mut frontier = Frontier {
        tree_size: u64::MAX,
        hashes: peaks,
    };
    let snapshot = frontier.clone();
    let leaf = ref_leaf_hash(b"overflow-leaf");

    let res =
        VerifiedTlogCore::frontier_append(&TestSha256, &mut frontier, leaf, Ghost::assume_new());
    assert_eq!(res, Err(AppendError::TreeSizeOverflow));
    assert_eq!(frontier, snapshot);
}

// ===========================================================================
// 2. Tile Geometry, Tile Paths & Entry Bundles (`TileAndBundleContract`)
// ===========================================================================

#[test]
fn tile_geometry_c2sp_boundary_table_and_worked_examples() {
    // Explicit C2SP tlog-tiles.md:125-129 worked examples: s = 70,000 and s = 256.
    assert_eq!(VerifiedTlogCore::tile_full_count(70_000, 0), 273);
    assert_eq!(VerifiedTlogCore::tile_partial_width(70_000, 0), 112);
    assert_eq!(VerifiedTlogCore::tile_full_count(70_000, 1), 1);
    assert_eq!(VerifiedTlogCore::tile_partial_width(70_000, 1), 17);
    assert_eq!(VerifiedTlogCore::tile_full_count(70_000, 2), 0);
    assert_eq!(VerifiedTlogCore::tile_partial_width(70_000, 2), 1);
    assert_eq!(VerifiedTlogCore::tile_full_count(70_000, 3), 0);
    assert_eq!(VerifiedTlogCore::tile_partial_width(70_000, 3), 0);

    assert_eq!(VerifiedTlogCore::tile_full_count(256, 0), 1);
    assert_eq!(VerifiedTlogCore::tile_partial_width(256, 0), 0);
    assert_eq!(VerifiedTlogCore::tile_full_count(256, 1), 0);
    assert_eq!(VerifiedTlogCore::tile_partial_width(256, 1), 1);

    let boundary_sizes: &[u64] = &[0, 1, 255, 256, 257, 65_536, 65_537, u64::MAX];
    for &s in boundary_sizes {
        for level in 0..=MAX_TILE_LEVEL_SYNTAX {
            let pw = VerifiedTlogCore::tile_partial_width(s, level);
            let fc = VerifiedTlogCore::tile_full_count(s, level);

            if level > MAX_TILE_LEVEL_U64 {
                assert_eq!(
                    pw, 0,
                    "level >= 8 must have partial_width == 0 (s={s}, l={level})"
                );
            } else {
                let div = 256u128.pow(u32::from(level));
                let expected_pw = ((u128::from(s) / div) % 256) as u8;
                assert_eq!(pw, expected_pw, "partial_width mismatch (s={s}, l={level})");
            }

            if level >= MAX_TILE_LEVEL_U64 {
                assert_eq!(
                    fc, 0,
                    "level >= 7 must have full_count == 0 (s={s}, l={level})"
                );
            } else {
                let div = 256u128.pow(u32::from(level) + 1);
                let expected_fc = (u128::from(s) / div) as u64;
                assert_eq!(fc, expected_fc, "full_count mismatch (s={s}, l={level})");
            }
        }
    }

    // Also test levels beyond MAX_TILE_LEVEL_SYNTAX (e.g. 64, 255) don't panic or shift-overflow.
    for level in [64u8, 128, 255] {
        assert_eq!(VerifiedTlogCore::tile_partial_width(u64::MAX, level), 0);
        assert_eq!(VerifiedTlogCore::tile_full_count(u64::MAX, level), 0);
    }
}

#[test]
fn tile_path_c2sp_worked_examples_and_roundtrips() {
    let cases: &[(TilePath, &[u8])] = &[
        (
            TilePath::HashTile {
                level: 0,
                index: 1_234_067,
                partial_width: None,
            },
            b"tile/0/x001/x234/067",
        ),
        (
            TilePath::EntryBundle {
                index: 1_234_067,
                partial_width: None,
            },
            b"tile/entries/x001/x234/067",
        ),
        (
            TilePath::HashTile {
                level: 0,
                index: 0,
                partial_width: None,
            },
            b"tile/0/000",
        ),
        (
            TilePath::HashTile {
                level: 0,
                index: 999,
                partial_width: None,
            },
            b"tile/0/999",
        ),
        (
            TilePath::HashTile {
                level: 0,
                index: 1_000,
                partial_width: None,
            },
            b"tile/0/x001/000",
        ),
        (
            TilePath::HashTile {
                level: 63,
                index: u64::MAX,
                partial_width: Some(255),
            },
            b"tile/63/x018/x446/x744/x073/x709/x551/615.p/255",
        ),
        (
            TilePath::EntryBundle {
                index: u64::MAX,
                partial_width: Some(1),
            },
            b"tile/entries/x018/x446/x744/x073/x709/x551/615.p/1",
        ),
        (
            TilePath::EntryBundle {
                index: 0,
                partial_width: Some(112),
            },
            b"tile/entries/000.p/112",
        ),
    ];

    for &(path, expected_wire) in cases {
        let encoded =
            VerifiedTlogCore::encode_tile_path(path).expect("valid tile path must encode");
        assert_eq!(encoded.as_slice(), expected_wire);
        let decoded =
            VerifiedTlogCore::decode_tile_path(&encoded).expect("canonical wire path must decode");
        assert_eq!(decoded, path);
    }
}

#[test]
fn tile_path_rejects_non_canonical_syntax_and_overflow() {
    // Encoder must reject invalid structs.
    assert!(VerifiedTlogCore::encode_tile_path(TilePath::HashTile {
        level: 64,
        index: 0,
        partial_width: None,
    })
    .is_err());
    assert!(VerifiedTlogCore::encode_tile_path(TilePath::HashTile {
        level: 0,
        index: 0,
        partial_width: Some(0),
    })
    .is_err());
    assert!(VerifiedTlogCore::encode_tile_path(TilePath::EntryBundle {
        index: 0,
        partial_width: Some(0),
    })
    .is_err());

    let invalid_paths: &[&[u8]] = &[
        b"",
        b"tile/0/x000/000",
        b"tile/0/x000/001",
        b"tile/entries/x000/000",
        b"tile/00/000",
        b"tile/+0/000",
        b"tile/-1/000",
        b"tile/64/000",
        b"tile/256/000",
        b"tile/0/000.p/0",
        b"tile/0/000.p/01",
        b"tile/0/000.p/+1",
        b"tile/0/000.p/256",
        b"tile/entries/000.p/0",
        b"tile/entries/000.p/256",
        b"tile/0/00",
        b"tile/0/0000",
        b"tile/0/x999/x999/x999/x999/x999/x999/999",
        b"tile/0/x018/x446/x744/x073/x709/x551/616", // u64::MAX + 1
        b"tile/0/000/",
        b"/tile/0/000",
        b"tile/0/X001/000",
        b"tile/0/x001/x000",
        b"tile/0/001/000",
        b"tile/0/000.p/",
        b"tile/0/000.q/1",
        b"tile/0/00a",
        b"tile/0/x001/000.p/1/",
    ];

    for &raw in invalid_paths {
        assert!(
            VerifiedTlogCore::decode_tile_path(raw).is_err(),
            "malformed tile path MUST be rejected: {:?}",
            String::from_utf8_lossy(raw)
        );
    }
}

#[test]
fn entry_bundle_valid_boundaries_and_roundtrips() {
    // 1 zero-length entry.
    let zero_entry = [Vec::new()];
    let encoded =
        VerifiedTlogCore::encode_entry_bundle(&zero_entry).expect("single empty entry valid");
    assert_eq!(encoded.as_slice(), &[0x00, 0x00]);
    assert_eq!(
        VerifiedTlogCore::decode_entry_bundle(&encoded, 1).expect("decode single empty entry"),
        zero_entry
    );

    // 256 mixed entries including zero-length and multi-byte entries.
    let full_256: Vec<Vec<u8>> = (0..TILE_WIDTH)
        .map(|i| {
            if i % 7 == 0 {
                Vec::new()
            } else {
                vec![(i & 0xff) as u8; i]
            }
        })
        .collect();
    let encoded_256 =
        VerifiedTlogCore::encode_entry_bundle(&full_256).expect("256-entry bundle valid");
    let decoded_256 = VerifiedTlogCore::decode_entry_bundle(&encoded_256, TILE_WIDTH)
        .expect("decode 256-entry bundle");
    assert_eq!(decoded_256, full_256);

    // Single 65,535-byte entry (exact u16::MAX).
    let max_entry = [vec![0xCDu8; MAX_ENTRY_BYTES]];
    let encoded_max =
        VerifiedTlogCore::encode_entry_bundle(&max_entry).expect("65,535-byte entry valid");
    assert_eq!(encoded_max.len(), 2 + MAX_ENTRY_BYTES);
    assert_eq!(&encoded_max[..2], &[0xFF, 0xFF]);
    assert_eq!(
        VerifiedTlogCore::decode_entry_bundle(&encoded_max, 1).expect("decode 65,535-byte entry"),
        max_entry
    );
}

#[test]
fn entry_bundle_rejections_counts_sizes_and_framing() {
    // 0 entries rejected.
    assert!(VerifiedTlogCore::encode_entry_bundle(&[]).is_err());

    // 257 entries rejected.
    let too_many: Vec<Vec<u8>> = (0..=TILE_WIDTH).map(|_| vec![1u8]).collect();
    assert!(VerifiedTlogCore::encode_entry_bundle(&too_many).is_err());

    // 65,536-byte entry rejected.
    let too_large = [vec![0u8; MAX_ENTRY_BYTES + 1]];
    assert!(VerifiedTlogCore::encode_entry_bundle(&too_large).is_err());

    // Decoder rejections:
    // 1. expected_count == 0 or 257.
    assert!(VerifiedTlogCore::decode_entry_bundle(&[], 0).is_err());
    assert!(VerifiedTlogCore::decode_entry_bundle(&[0, 0], 0).is_err());
    let encoded_257_empty = vec![0u8; (TILE_WIDTH + 1) * 2];
    assert!(VerifiedTlogCore::decode_entry_bundle(&encoded_257_empty, TILE_WIDTH + 1).is_err());

    // 2. Truncated 1-byte header.
    assert!(VerifiedTlogCore::decode_entry_bundle(&[0x00], 1).is_err());

    // 3. Truncated entry payload (header claims 4 bytes, only 3 follow).
    assert!(VerifiedTlogCore::decode_entry_bundle(&[0x00, 0x04, 1, 2, 3], 1).is_err());

    // 4. Trailing extra byte after complete entry.
    assert!(VerifiedTlogCore::decode_entry_bundle(&[0x00, 0x02, b'a', b'b', 0x00], 1).is_err());

    // 5. Wrong expected_count (too few or too many).
    let two_entries = [b"hi".to_vec(), b"there".to_vec()];
    let wire = VerifiedTlogCore::encode_entry_bundle(&two_entries).expect("valid two entries");
    assert!(VerifiedTlogCore::decode_entry_bundle(&wire, 1).is_err());
    assert!(VerifiedTlogCore::decode_entry_bundle(&wire, 3).is_err());
}

// ===========================================================================
// 3. C2SP Signed-Note, `vkey`, `CosignedSubtree` & Witness
// ===========================================================================

#[test]
fn vkey_c2sp_signed_note_worked_example_530d903a() {
    // Verbatim from c2sp.org/signed-note lines 181-189.
    const WORKED_VKEY: &[u8] =
        b"example.com/foo+530d903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k";

    let vk = VerifiedTlogCore::parse_vkey(&TestSha256, WORKED_VKEY)
        .expect("verbatim C2SP worked vkey must parse");
    assert_eq!(vk.key_name, b"example.com/foo");
    assert_eq!(vk.key_id, KeyId([0x53, 0x0d, 0x90, 0x3a]));
    assert_eq!(vk.sig_type, SignatureType::Ed25519);
    assert_eq!(vk.public_key.len(), ED25519_PUBLIC_KEY_LEN);

    // Recompute SHA-256(key_name || 0x0A || 0x01 || pk)[:4] independently.
    assert_eq!(
        ref_key_id(&vk.key_name, SIG_TYPE_ED25519, &vk.public_key),
        KeyId([0x53, 0x0d, 0x90, 0x3a])
    );
}

#[test]
fn vkey_plus_in_b64_and_ed25519_vs_mldsa44_key_name_length_rules() {
    // Construct an Ed25519 public key whose Base64(0x01 || pk) contains '+'.
    // Byte triplet (0x01, 0x00, 0x3E) encodes char 3 as B64[62] == '+'.
    let mut pk_with_plus = [0u8; ED25519_PUBLIC_KEY_LEN];
    pk_with_plus[1] = 0x3E;
    let key_id = ref_key_id(b"example.com/plus-b64", SIG_TYPE_ED25519, &pk_with_plus);
    let raw_plus = build_vkey_string(
        b"example.com/plus-b64",
        key_id,
        SIG_TYPE_ED25519,
        &pk_with_plus,
    );
    // Confirm there are at least 3 '+' bytes in the vkey (2 separators + >=1 in Base64).
    assert!(raw_plus.iter().filter(|&&b| b == b'+').count() >= 3);
    let parsed_plus = VerifiedTlogCore::parse_vkey(&TestSha256, &raw_plus)
        .expect("vkey with '+' inside Base64 payload must parse");
    assert_eq!(parsed_plus.public_key, pk_with_plus);

    // Ed25519 key name > 255 bytes (256 bytes) MUST be accepted per spec_vkey_wf.
    let long_name_256 = vec![b'e'; MAX_ORIGIN_OR_COSIGNER_NAME_BYTES + 1];
    let long_ed_id = ref_key_id(&long_name_256, SIG_TYPE_ED25519, &pk_with_plus);
    let raw_long_ed =
        build_vkey_string(&long_name_256, long_ed_id, SIG_TYPE_ED25519, &pk_with_plus);
    let parsed_long_ed = VerifiedTlogCore::parse_vkey(&TestSha256, &raw_long_ed)
        .expect("Ed25519 vkey with 256-byte key name must be accepted");
    assert_eq!(parsed_long_ed.key_name, long_name_256);

    // ML-DSA-44 key name of exactly 255 bytes MUST be accepted.
    let name_255 = vec![b'm'; MAX_ORIGIN_OR_COSIGNER_NAME_BYTES];
    let ml_pk = vec![0x33u8; ML_DSA_44_PUBLIC_KEY_LEN];
    let ml_id_255 = ref_key_id(&name_255, SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, &ml_pk);
    let raw_ml_255 = build_vkey_string(
        &name_255,
        ml_id_255,
        SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
        &ml_pk,
    );
    let parsed_ml_255 = VerifiedTlogCore::parse_vkey(&TestSha256, &raw_ml_255)
        .expect("ML-DSA-44 vkey with 255-byte key name must be accepted");
    assert_eq!(
        parsed_ml_255.sig_type,
        SignatureType::MlDsa44CheckpointCosig
    );
    assert_eq!(parsed_ml_255.public_key, ml_pk);

    // ML-DSA-44 key name of 256 bytes MUST be rejected.
    let ml_id_256 = ref_key_id(&long_name_256, SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG, &ml_pk);
    let raw_ml_256 = build_vkey_string(
        &long_name_256,
        ml_id_256,
        SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
        &ml_pk,
    );
    assert!(
        VerifiedTlogCore::parse_vkey(&TestSha256, &raw_ml_256).is_err(),
        "ML-DSA-44 vkey with 256-byte key name must be rejected"
    );
}

#[test]
fn vkey_rejections_hex_keyid_sigtype_lengths_and_noncanonical_b64() {
    // Uppercase hex key ID rejected (using worked example with 530D903A).
    let upper_hex = b"example.com/foo+530D903a+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k";
    assert!(VerifiedTlogCore::parse_vkey(&TestSha256, upper_hex).is_err());

    // Wrong key ID rejected.
    let wrong_id = b"example.com/foo+530d903b+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k";
    assert!(VerifiedTlogCore::parse_vkey(&TestSha256, wrong_id).is_err());

    // Short / long hex key ID rejected.
    let short_id = b"example.com/foo+530d903+AekyeRrm56hApGFkyQR4ZCbV54Id2LKaANYcrnKv3U2k";
    assert!(VerifiedTlogCore::parse_vkey(&TestSha256, short_id).is_err());

    // Unsupported signature types 0x02, 0x04, 0x05, 0xff rejected (even with matching key ID).
    let pk32 = [0x11u8; ED25519_PUBLIC_KEY_LEN];
    for unsupported in [0x02u8, 0x04, 0x05, 0xff] {
        let kid = ref_key_id(b"example.com/unsup", unsupported, &pk32);
        let raw = build_vkey_string(b"example.com/unsup", kid, unsupported, &pk32);
        assert!(
            VerifiedTlogCore::parse_vkey(&TestSha256, &raw).is_err(),
            "sig type 0x{unsupported:02x} must be rejected"
        );
    }

    // Wrong public key lengths: 31 / 33 for Ed25519; 1311 / 1313 for ML-DSA-44.
    for bad_len in [31usize, 33] {
        let bad_pk = vec![0x22u8; bad_len];
        let kid = ref_key_id(b"example.com/edlen", SIG_TYPE_ED25519, &bad_pk);
        let raw = build_vkey_string(b"example.com/edlen", kid, SIG_TYPE_ED25519, &bad_pk);
        assert!(VerifiedTlogCore::parse_vkey(&TestSha256, &raw).is_err());
    }
    for bad_len in [1311usize, 1313] {
        let bad_pk = vec![0x22u8; bad_len];
        let kid = ref_key_id(
            b"example.com/mllen",
            SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
            &bad_pk,
        );
        let raw = build_vkey_string(
            b"example.com/mllen",
            kid,
            SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
            &bad_pk,
        );
        assert!(VerifiedTlogCore::parse_vkey(&TestSha256, &raw).is_err());
    }

    // Non-canonical Base64 in ML-DSA-44 vkey (1 + 1312 = 1313 bytes -> 1 '=' padding, 2 unused bits).
    let ml_pk = vec![0x44u8; ML_DSA_44_PUBLIC_KEY_LEN];
    let ml_id = ref_key_id(
        b"example.com/mlb64",
        SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
        &ml_pk,
    );
    let mut raw_key = Vec::with_capacity(1 + ml_pk.len());
    raw_key.push(SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG);
    raw_key.extend_from_slice(&ml_pk);
    let bad_b64 = corrupt_b64_trailing_bits(&b64_encode(&raw_key));
    let mut bad_vkey = Vec::new();
    bad_vkey.extend_from_slice(b"example.com/mlb64+");
    bad_vkey.extend_from_slice(&hex_lower(&ml_id.0));
    bad_vkey.push(b'+');
    bad_vkey.extend_from_slice(&bad_b64);
    assert!(
        VerifiedTlogCore::parse_vkey(&TestSha256, &bad_vkey).is_err(),
        "non-canonical Base64 trailing bits in ML-DSA-44 vkey must be rejected"
    );

    // Invalid key names (empty, space, control char).
    for bad_name in [&b""[..], b"bad name", b"bad\tname", b"bad\nname"] {
        let kid = ref_key_id(bad_name, SIG_TYPE_ED25519, &pk32);
        let raw = build_vkey_string(bad_name, kid, SIG_TYPE_ED25519, &pk32);
        assert!(VerifiedTlogCore::parse_vkey(&TestSha256, &raw).is_err());
    }
}

#[test]
fn cosigned_subtree_exact_wire_encoding_and_zero_timestamp() {
    let cosigner = b"witness.example/cosigner42";
    let origin = b"rome.ct.example.com/tevere";
    let timestamp = 0x0102_0304_0506_0708u64;
    let tree_size = 0x1122_3344_5566_7788u64;
    let root = Hash32([0xA5u8; 32]);

    let encoded = VerifiedTlogCore::encode_checkpoint_cosig_message(
        cosigner, timestamp, origin, tree_size, root,
    )
    .expect("valid CosignedSubtree checkpoint message must encode");

    let mut expected = Vec::new();
    expected.extend_from_slice(b"subtree/v1\n\0");
    expected.push(cosigner.len() as u8);
    expected.extend_from_slice(cosigner);
    expected.extend_from_slice(&timestamp.to_be_bytes());
    expected.push(origin.len() as u8);
    expected.extend_from_slice(origin);
    expected.extend_from_slice(&0u64.to_be_bytes()); // start == 0 for checkpoints
    expected.extend_from_slice(&tree_size.to_be_bytes());
    expected.extend_from_slice(&root.0);

    assert_eq!(encoded, expected);

    // timestamp == 0 MUST return Err(NoteError::ZeroCosigTimestamp).
    assert_eq!(
        VerifiedTlogCore::encode_checkpoint_cosig_message(cosigner, 0, origin, tree_size, root),
        Err(NoteError::ZeroCosigTimestamp)
    );
    // Even if a name is also invalid, contract locks `timestamp == 0 ==> Err(ZeroCosigTimestamp)`.
    assert_eq!(
        VerifiedTlogCore::encode_checkpoint_cosig_message(b"", 0, b"bad name", tree_size, root),
        Err(NoteError::ZeroCosigTimestamp)
    );
}

#[test]
fn cosigned_subtree_name_and_origin_validation_counterexamples() {
    let root = ref_empty_root();
    let ts = 1_700_000_000u64;

    // 255-byte cosigner & 255-byte origin accepted; valid non-ASCII UTF-8 accepted.
    let name_255 = vec![b'a'; MAX_ORIGIN_OR_COSIGNER_NAME_BYTES];
    assert!(
        VerifiedTlogCore::encode_checkpoint_cosig_message(&name_255, ts, &name_255, 1, root)
            .is_ok()
    );
    assert!(VerifiedTlogCore::encode_checkpoint_cosig_message(
        "example.com/café".as_bytes(),
        ts,
        "example.com/日本語".as_bytes(),
        1,
        root,
    )
    .is_ok());

    // 256-byte cosigner or origin rejected.
    let name_256 = vec![b'a'; MAX_ORIGIN_OR_COSIGNER_NAME_BYTES + 1];
    assert!(VerifiedTlogCore::encode_checkpoint_cosig_message(
        &name_256,
        ts,
        b"ok/origin",
        1,
        root
    )
    .is_err());
    assert!(VerifiedTlogCore::encode_checkpoint_cosig_message(
        b"ok/cosigner",
        ts,
        &name_256,
        1,
        root
    )
    .is_err());

    // Forbidden names: empty, Unicode spaces, '+', control chars < 0x20, invalid UTF-8.
    let forbidden: &[&[u8]] = &[
        b"",
        b"a b",              // U+0020 SPACE
        b"a\xC2\x85b",       // U+0085 NEXT LINE
        b"a\xC2\xA0b",       // U+00A0 NO-BREAK SPACE
        b"a\xE1\x9A\x80b",   // U+1680 OGHAM SPACE MARK
        b"a\xE2\x80\x80b",   // U+2000 EN QUAD
        b"a\xE2\x80\x8Ab",   // U+200A HAIR SPACE
        b"a\xE2\x80\xA8b",   // U+2028 LINE SEPARATOR
        b"a\xE2\x80\xA9b",   // U+2029 PARAGRAPH SEPARATOR
        b"a\xE2\x80\xAFb",   // U+202F NARROW NO-BREAK SPACE
        b"a\xE2\x81\x9Fb",   // U+205F MEDIUM MATHEMATICAL SPACE
        b"a\xE3\x80\x80b",   // U+3000 IDEOGRAPHIC SPACE
        b"a+b",              // U+002B PLUS SIGN
        b"a\x00b",           // U+0000 NUL
        b"a\tb",             // U+0009 TAB
        b"a\nb",             // U+000A LF
        b"a\rb",             // U+000D CR
        b"a\x1Fb",           // U+001F UNIT SEPARATOR
        &[b'a', 0xFF, b'b'], // Invalid UTF-8
        &[0xC0, 0xAF],       // Overlong UTF-8
        &[0xED, 0xA0, 0x80], // UTF-16 surrogate code point
    ];

    for &bad in forbidden {
        assert!(
            VerifiedTlogCore::encode_checkpoint_cosig_message(bad, ts, b"ok/origin", 1, root)
                .is_err(),
            "cosigner name {bad:?} must be rejected"
        );
        assert!(
            VerifiedTlogCore::encode_checkpoint_cosig_message(b"ok/cosigner", ts, bad, 1, root)
                .is_err(),
            "origin name {bad:?} must be rejected"
        );
    }
}

#[test]
fn checkpoint_note_hybrid_ed25519_and_mldsa44_min_cosig_timestamp() {
    let origin = b"example.com/hybrid-log";
    let root = ref_mth(&make_test_leaves(7));
    let tree_size = 7u64;

    let ed_vk = make_ed25519_vkey(origin, 1);
    let ml_vk1 = make_mldsa44_vkey(b"witness1.example/pq", 2);
    let ml_vk2 = make_mldsa44_vkey(b"witness2.example/pq", 3);

    // Hybrid 0x01 + two 0x06 keys with extension lines -> passes and returns min timestamp.
    let body = build_checkpoint_body(
        origin,
        tree_size,
        root,
        &[b"extension one with spaces + plus", b"ext-2"],
    );
    let sig_ed = sign_ed25519_line(&ed_vk, &body);
    let sig_ml1 = sign_mldsa44_line(&ml_vk1, 1_700_000_500, origin, tree_size, root);
    let sig_ml2 = sign_mldsa44_line(&ml_vk2, 1_700_000_123, origin, tree_size, root);
    let note = assemble_note(&body, &[sig_ed.clone(), sig_ml1, sig_ml2]);

    let required = [ed_vk.clone(), ml_vk1, ml_vk2];
    let verified = VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note,
        origin,
        &required,
    )
    .expect("hybrid 0x01 + 0x06 checkpoint with extension lines must verify");
    assert_eq!(verified.origin(), origin);
    assert_eq!(verified.tree_size(), tree_size);
    assert_eq!(verified.root_hash(), root);
    assert_eq!(verified.min_cosig_timestamp(), Some(1_700_000_123));

    // Ed25519-only checkpoint returns min_cosig_timestamp == None.
    let ed_only_note = assemble_note(&body, &[sig_ed]);
    let verified_ed = VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &ed_only_note,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .expect("Ed25519-only checkpoint must verify");
    assert_eq!(verified_ed.min_cosig_timestamp(), None);
}

#[test]
fn checkpoint_note_standalone_mldsa44_and_extension_line_policy() {
    let origin = b"example.com/pq-only";
    let ml_vk = make_mldsa44_vkey(origin, 11);
    let ed_vk = make_ed25519_vkey(b"example.com/optional-ed", 12);

    // 1. Standalone 0x06 checkpoint with zero extension lines passes (also test size 0 and u64::MAX).
    for (size, root) in [(0u64, ref_empty_root()), (u64::MAX, Hash32([0x77; 32]))] {
        let body = build_checkpoint_body(origin, size, root, &[]);
        let sig_ml = sign_mldsa44_line(&ml_vk, 1_700_000_999, origin, size, root);
        let note = assemble_note(&body, &[sig_ml]);
        let vc = VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note,
            origin,
            std::slice::from_ref(&ml_vk),
        )
        .expect("standalone 0x06 checkpoint with 0 extension lines must pass");
        assert_eq!(vc.tree_size(), size);
        assert_eq!(vc.root_hash(), root);
        assert_eq!(vc.min_cosig_timestamp(), Some(1_700_000_999));
    }

    // 2. Standalone 0x06 checkpoint with non-empty extension lines MUST BE REJECTED!
    let body_with_ext = build_checkpoint_body(origin, 10, Hash32([0x33; 32]), &[b"unauth-ext"]);
    let sig_ml = sign_mldsa44_line(&ml_vk, 1_700_000_999, origin, 10, Hash32([0x33; 32]));
    let note_pq_ext = assemble_note(&body_with_ext, std::slice::from_ref(&sig_ml));
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_pq_ext,
            origin,
            std::slice::from_ref(&ml_vk),
        )
        .is_err(),
        "0x06-only checkpoint with extension lines must be rejected"
    );

    // 3. Even if an unrequired 0x01 Ed25519 signature is present in the note, if `required_vkeys`
    // only requires 0x06, extension lines MUST STILL be rejected!
    let sig_ed = sign_ed25519_line(&ed_vk, &body_with_ext);
    let note_unrequired_ed = assemble_note(&body_with_ext, &[sig_ed, sig_ml]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_unrequired_ed,
            origin,
            std::slice::from_ref(&ml_vk),
        )
        .is_err(),
        "extension lines require a REQUIRED 0x01 key to verify"
    );

    // 4. Once that 0x01 key IS required in policy, the exact same note passes!
    let required_both = [ed_vk, ml_vk];
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_unrequired_ed,
        origin,
        &required_both,
    )
    .is_ok());
}

#[test]
fn checkpoint_note_ignores_unknown_signatures_including_long_names_and_partial_collisions() {
    let origin = b"example.com/unknown-sigs";
    let root = ref_leaf_hash(b"only-leaf");
    let ml_vk = make_mldsa44_vkey(origin, 21);

    let body = build_checkpoint_body(origin, 1, root, &[]);
    let valid_sig = sign_mldsa44_line(&ml_vk, 1_700_001_000, origin, 1, root);

    // Unknown key 1: name > 255 bytes (300 bytes), bogus payload.
    let long_unknown_name = vec![b'u'; 300];
    let unknown_long = build_sig_line(&long_unknown_name, KeyId([1, 2, 3, 4]), b"bogus-sig");

    // Unknown key 2: shares key_name with `ml_vk`, different key_id.
    let mut other_id = ml_vk.key_id;
    other_id.0[0] ^= 0xFF;
    let unknown_same_name = build_sig_line(&ml_vk.key_name, other_id, b"not-valid-anything");

    // Unknown key 3: shares key_id with `ml_vk`, different key_name.
    let unknown_same_id = build_sig_line(b"other.example/same-id", ml_vk.key_id, b"");

    let note = assemble_note(
        &body,
        &[unknown_long, unknown_same_name, valid_sig, unknown_same_id],
    );
    let vc = VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note,
        origin,
        std::slice::from_ref(&ml_vk),
    )
    .expect("unknown signatures (even >255B name or partial name/id match) must be ignored");
    assert_eq!(vc.tree_size(), 1);
    assert_eq!(vc.min_cosig_timestamp(), Some(1_700_001_000));
}

#[test]
fn checkpoint_note_rejects_malformed_encoding_and_noncanonical_fields() {
    let origin = b"example.com/malformed";
    let root = Hash32([0x42; 32]);
    let ed_vk = make_ed25519_vkey(origin, 31);
    let ml_vk = make_mldsa44_vkey(b"witness.example/malformed", 32);

    // 1. 0x06 cosignature with timestamp == 0 (even when oracle validates the signature bytes!).
    let body = build_checkpoint_body(origin, 5, root, &[]);
    let zero_ts_sig = sign_mldsa44_line(&ml_vk, 0, origin, 5, root);
    let note_zero_ts = assemble_note(&body, &[zero_ts_sig]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_zero_ts,
            origin,
            std::slice::from_ref(&ml_vk),
        )
        .is_err(),
        "0x06 cosignature with timestamp == 0 must be rejected"
    );

    // 2. Non-canonical Base64 in root hash (32 bytes -> 1 '=' padding, 2 unused bits).
    let bad_root_b64 = corrupt_b64_trailing_bits(&b64_encode(&root.0));
    let mut bad_root_body = Vec::new();
    bad_root_body.extend_from_slice(origin);
    bad_root_body.extend_from_slice(b"\n5\n");
    bad_root_body.extend_from_slice(&bad_root_b64);
    bad_root_body.push(b'\n');
    let sig_over_bad_root_body = sign_ed25519_line(&ed_vk, &bad_root_body);
    let note_bad_root_b64 = assemble_note(&bad_root_body, &[sig_over_bad_root_body]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_bad_root_b64,
            origin,
            std::slice::from_ref(&ed_vk),
        )
        .is_err(),
        "non-canonical Base64 root hash must be rejected"
    );

    // 3. Non-canonical Base64 in Ed25519 signature line (4 + 64 = 68 bytes -> 1 '=' padding).
    let ed_sig = MockSigOracle::sign(SignatureType::Ed25519, &ed_vk.public_key, &body);
    let mut ed_raw = Vec::with_capacity(68);
    ed_raw.extend_from_slice(&ed_vk.key_id.0);
    ed_raw.extend_from_slice(&ed_sig);
    let bad_ed_b64 = corrupt_b64_trailing_bits(&b64_encode(&ed_raw));
    let mut bad_ed_sig_line = Vec::new();
    bad_ed_sig_line.extend_from_slice(&[0xE2, 0x80, 0x94, 0x20]);
    bad_ed_sig_line.extend_from_slice(&ed_vk.key_name);
    bad_ed_sig_line.push(b' ');
    bad_ed_sig_line.extend_from_slice(&bad_ed_b64);
    bad_ed_sig_line.push(b'\n');
    let note_bad_ed_b64 = assemble_note(&body, &[bad_ed_sig_line]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_bad_ed_b64,
            origin,
            std::slice::from_ref(&ed_vk),
        )
        .is_err(),
        "non-canonical Base64 in Ed25519 signature must be rejected"
    );

    // 4. Non-canonical Base64 in ML-DSA-44 signature line (4 + 8 + 2420 = 2432 bytes -> 1 '=' padding).
    let ml_msg = ref_cosigned_subtree_bytes(&ml_vk.key_name, 1_700_000_005, origin, 5, root);
    let ml_sig = MockSigOracle::sign(
        SignatureType::MlDsa44CheckpointCosig,
        &ml_vk.public_key,
        &ml_msg,
    );
    let mut ml_raw = Vec::with_capacity(4 + 8 + ML_DSA_44_SIGNATURE_LEN);
    ml_raw.extend_from_slice(&ml_vk.key_id.0);
    ml_raw.extend_from_slice(&1_700_000_005u64.to_be_bytes());
    ml_raw.extend_from_slice(&ml_sig);
    let bad_ml_b64 = corrupt_b64_trailing_bits(&b64_encode(&ml_raw));
    let mut bad_ml_sig_line = Vec::new();
    bad_ml_sig_line.extend_from_slice(&[0xE2, 0x80, 0x94, 0x20]);
    bad_ml_sig_line.extend_from_slice(&ml_vk.key_name);
    bad_ml_sig_line.push(b' ');
    bad_ml_sig_line.extend_from_slice(&bad_ml_b64);
    bad_ml_sig_line.push(b'\n');
    let note_bad_ml_b64 = assemble_note(&body, &[bad_ml_sig_line]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &note_bad_ml_b64,
            origin,
            std::slice::from_ref(&ml_vk),
        )
        .is_err(),
        "non-canonical Base64 in ML-DSA-44 signature must be rejected"
    );

    // 5. Non-canonical Base64 in an UNKNOWN signature line (4 bytes -> '==' padding) also rejected.
    let valid_ed_sig = sign_ed25519_line(&ed_vk, &body);
    let bad_unknown_b64 = corrupt_b64_trailing_bits(&b64_encode(&[9, 8, 7, 6]));
    let mut bad_unknown_line = Vec::new();
    bad_unknown_line.extend_from_slice(&[0xE2, 0x80, 0x94, 0x20]);
    bad_unknown_line.extend_from_slice(b"unknown.example/k ");
    bad_unknown_line.extend_from_slice(&bad_unknown_b64);
    bad_unknown_line.push(b'\n');
    let note_bad_unknown = assemble_note(&body, &[valid_ed_sig.clone(), bad_unknown_line]);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_bad_unknown,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 6. Non-canonical tree size strings: "+5", "01", "00", "-1", "", u64::MAX + 1.
    for bad_size in ["+5", "01", "00", "-1", "", "18446744073709551616"] {
        let mut bad_body = Vec::new();
        bad_body.extend_from_slice(origin);
        bad_body.push(b'\n');
        bad_body.extend_from_slice(bad_size.as_bytes());
        bad_body.push(b'\n');
        bad_body.extend_from_slice(&b64_encode(&root.0));
        bad_body.push(b'\n');
        let sig = sign_ed25519_line(&ed_vk, &bad_body);
        let note = assemble_note(&bad_body, &[sig]);
        assert!(
            VerifiedTlogCore::verify_checkpoint_note(
                &TestSha256,
                &MockSigOracle,
                &note,
                origin,
                std::slice::from_ref(&ed_vk),
            )
            .is_err(),
            "non-canonical tree size {bad_size:?} must be rejected"
        );
    }

    // 7. Duplicate (key_name, key_id) lines: both for known key and for two unknown keys.
    let dup_known_note = assemble_note(&body, &[valid_ed_sig.clone(), valid_ed_sig.clone()]);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &dup_known_note,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());
    let unk1 = build_sig_line(b"dup.example/u", KeyId([1, 2, 3, 4]), b"aaa");
    let unk2 = build_sig_line(b"dup.example/u", KeyId([1, 2, 3, 4]), b"bbb");
    let dup_unknown_note = assemble_note(&body, &[valid_ed_sig.clone(), unk1, unk2]);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &dup_unknown_note,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 8. Forbidden control characters (\r, \t, \0) in body/extension.
    for bad_ext in [&b"has\rcr"[..], b"has\ttab", b"has\x00nul"] {
        let bad_body = build_checkpoint_body(origin, 5, root, &[bad_ext]);
        let sig = sign_ed25519_line(&ed_vk, &bad_body);
        let note = assemble_note(&bad_body, &[sig]);
        assert!(
            VerifiedTlogCore::verify_checkpoint_note(
                &TestSha256,
                &MockSigOracle,
                &note,
                origin,
                std::slice::from_ref(&ed_vk),
            )
            .is_err(),
            "control char in extension {bad_ext:?} must be rejected"
        );
    }

    // 9. CRLF line endings rejected.
    let crlf_note = format!(
        "{}\r\n5\r\n{}\r\n\r\n{}",
        std::str::from_utf8(origin).unwrap(),
        std::str::from_utf8(&b64_encode(&root.0)).unwrap(),
        std::str::from_utf8(&valid_ed_sig).unwrap()
    );
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        crlf_note.as_bytes(),
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 10. Missing blank-line separator between body and signature line.
    let mut no_sep = body.clone();
    no_sep.extend_from_slice(&valid_ed_sig);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &no_sep,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 11. Missing trailing newline on last signature line.
    let mut no_trailing_nl = assemble_note(&body, &[valid_ed_sig]);
    assert_eq!(no_trailing_nl.pop(), Some(b'\n'));
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &no_trailing_nl,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 12. Empty extension line (extra blank line inside body) rejected.
    let body_empty_ext = build_checkpoint_body(origin, 5, root, &[b"", b"after-blank"]);
    let sig_empty_ext = sign_ed25519_line(&ed_vk, &body_empty_ext);
    let note_empty_ext = assemble_note(&body_empty_ext, &[sig_empty_ext]);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_empty_ext,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());
}

#[test]
fn checkpoint_note_limits_and_policy_failures() {
    let origin = b"example.com/limits";
    let root = Hash32([0x55; 32]);
    let ed_vk = make_ed25519_vkey(origin, 41);
    let ml_vk = make_mldsa44_vkey(b"witness.example/limits", 42);
    let body = build_checkpoint_body(origin, 42, root, &[]);
    let valid_ed_sig = sign_ed25519_line(&ed_vk, &body);

    // 1. Exact MAX_SIGNATURES (64) passes; MAX_SIGNATURES + 1 (65) fails.
    let mut sigs_64 = vec![valid_ed_sig.clone()];
    for i in 1..MAX_SIGNATURES {
        let name = format!("unk{i}.example/k");
        sigs_64.push(build_sig_line(
            name.as_bytes(),
            KeyId([0, 0, 0, i as u8]),
            b"x",
        ));
    }
    assert_eq!(sigs_64.len(), MAX_SIGNATURES);
    let note_64 = assemble_note(&body, &sigs_64);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_64,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_ok());

    let mut sigs_65 = sigs_64;
    sigs_65.push(build_sig_line(
        b"unk64.example/k",
        KeyId([0, 0, 1, 0]),
        b"x",
    ));
    assert_eq!(sigs_65.len(), MAX_SIGNATURES + 1);
    let note_65 = assemble_note(&body, &sigs_65);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_65,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 2. Exact MAX_NOTE_BYTES passes; MAX_NOTE_BYTES + 1 fails.
    let base_note_len = assemble_note(&body, std::slice::from_ref(&valid_ed_sig)).len();
    let pad_exact = MAX_NOTE_BYTES - base_note_len - 1; // +1 for extension '\n'
    let ext_exact = vec![b'x'; pad_exact];
    let body_exact = build_checkpoint_body(origin, 42, root, &[&ext_exact]);
    let note_exact = assemble_note(&body_exact, &[sign_ed25519_line(&ed_vk, &body_exact)]);
    assert_eq!(note_exact.len(), MAX_NOTE_BYTES);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_exact,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_ok());

    let ext_over = vec![b'x'; pad_exact + 1];
    let body_over = build_checkpoint_body(origin, 42, root, &[&ext_over]);
    let note_over = assemble_note(&body_over, &[sign_ed25519_line(&ed_vk, &body_over)]);
    assert_eq!(note_over.len(), MAX_NOTE_BYTES + 1);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &note_over,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 3. Wrong expected_origin rejected.
    let valid_note = assemble_note(&body, &[valid_ed_sig]);
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &valid_note,
        b"example.com/other-origin",
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 4. Known key failing signature verification rejected (flipped signature byte & wrong sig len).
    let mut bad_ed_payload = MockSigOracle::sign(SignatureType::Ed25519, &ed_vk.public_key, &body);
    bad_ed_payload[0] ^= 0x01;
    let bad_sig_note = assemble_note(
        &body,
        &[build_sig_line(
            &ed_vk.key_name,
            ed_vk.key_id,
            &bad_ed_payload,
        )],
    );
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &bad_sig_note,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());
    let short_sig_note = assemble_note(
        &body,
        &[build_sig_line(
            &ed_vk.key_name,
            ed_vk.key_id,
            &bad_ed_payload[..63],
        )],
    );
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &short_sig_note,
        origin,
        std::slice::from_ref(&ed_vk),
    )
    .is_err());

    // 5. Missing required key rejected.
    let two_required = [ed_vk.clone(), ml_vk.clone()];
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &valid_note,
        origin,
        &two_required,
    )
    .is_err());

    // 6. Duplicate policy vkeys rejected.
    let dup_policy = [ed_vk.clone(), ed_vk.clone()];
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &valid_note,
        origin,
        &dup_policy,
    )
    .is_err());

    // 7. Empty policy vkeys rejected.
    assert!(VerifiedTlogCore::verify_checkpoint_note(
        &TestSha256,
        &MockSigOracle,
        &valid_note,
        origin,
        &[],
    )
    .is_err());

    // 8. Hand-constructed VerifierKeys with mismatched key_id MUST be rejected even when the
    // note carries a signature line matching that bogus key_id and passing SignatureOracle!
    let mut forged_ed_vk = ed_vk;
    forged_ed_vk.key_id.0[0] ^= 0xFF;
    let forged_ed_note = assemble_note(&body, &[sign_ed25519_line(&forged_ed_vk, &body)]);
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &forged_ed_note,
            origin,
            std::slice::from_ref(&forged_ed_vk),
        )
        .is_err(),
        "hand-constructed Ed25519 VerifierKey with mismatched key_id must be rejected"
    );

    let mut forged_ml_vk = ml_vk;
    forged_ml_vk.key_id.0[3] ^= 0x01;
    let forged_ml_note = assemble_note(
        &body,
        &[sign_mldsa44_line(
            &forged_ml_vk,
            1_700_000_042,
            origin,
            42,
            root,
        )],
    );
    assert!(
        VerifiedTlogCore::verify_checkpoint_note(
            &TestSha256,
            &MockSigOracle,
            &forged_ml_note,
            origin,
            std::slice::from_ref(&forged_ml_vk),
        )
        .is_err(),
        "hand-constructed ML-DSA-44 VerifierKey with mismatched key_id must be rejected"
    );
}

#[test]
fn witness_init_and_initial_advance_boundaries() {
    let origin = b"example.com/witness-init";
    let vk = make_mldsa44_vkey(origin, 51);
    let leaves = make_test_leaves(5);
    let root5 = ref_mth(&leaves);

    let mut state = VerifiedTlogCore::witness_init(
        &TestSha256,
        &MockSigOracle,
        origin,
        std::slice::from_ref(&vk),
    );
    let initial_snapshot = state.clone();

    // 1. Equivocating root at size 0 (root != SHA-256("")) -> RootMismatchAtEqualSize, state unchanged.
    let bad_zero = make_verified_checkpoint(origin, 0, Hash32([0xFF; 32]), &vk);
    assert_eq!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &bad_zero, &[]),
        Err(WitnessError::RootMismatchAtEqualSize)
    );
    assert_eq!(state, initial_snapshot);

    // 2. Honest size 0 with non-empty proof -> Err, state unchanged.
    let honest_zero = make_verified_checkpoint(origin, 0, ref_empty_root(), &vk);
    assert!(VerifiedTlogCore::witness_advance(
        &TestSha256,
        &mut state,
        &honest_zero,
        &[Hash32([0; 32])],
    )
    .is_err());
    assert_eq!(state, initial_snapshot);

    // 3. Honest size 0 with empty proof -> Ok, state still at size 0.
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &honest_zero, &[]).is_ok());
    assert_eq!(state, initial_snapshot);

    // 4. Initial advance 0 -> 5 with non-empty proof -> Err, state unchanged at 0.
    let cp5 = make_verified_checkpoint(origin, 5, root5, &vk);
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp5, &[root5]).is_err());
    assert_eq!(state, initial_snapshot);

    // 5. Initial advance 0 -> 5 with empty proof -> Ok, state advances to (5, root5).
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp5, &[]).is_ok());
    assert_eq!(state.origin(), origin);
    assert_eq!(state.last_tree_size(), 5);
    assert_eq!(state.last_root_hash(), root5);
}

#[test]
fn witness_advance_monotonicity_equivocation_and_consistency_enforcement() {
    let origin = b"example.com/witness-monotone";
    let other_origin = b"example.com/other-log";
    let vk = make_ed25519_vkey(origin, 61);
    let wrong_policy_vk = make_ed25519_vkey(origin, 63);
    let other_vk = make_ed25519_vkey(other_origin, 62);

    let all_leaves = make_test_leaves(257);
    let mut state = VerifiedTlogCore::witness_init(
        &TestSha256,
        &MockSigOracle,
        origin,
        std::slice::from_ref(&vk),
    );

    // Initial observation at size 3.
    let root3 = ref_mth(&all_leaves[..3]);
    let cp3 = make_verified_checkpoint(origin, 3, root3, &vk);
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp3, &[]).is_ok());
    assert_eq!(state.last_tree_size(), 3);
    assert_eq!(state.last_root_hash(), root3);

    // Advance 3 -> 7 with honest consistency proof.
    let root7 = ref_mth(&all_leaves[..7]);
    let cp7 = make_verified_checkpoint(origin, 7, root7, &vk);
    let proof_3_7 = ref_cons_proof(&all_leaves[..7], 3);
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp7, &proof_3_7).is_ok());
    assert_eq!(state.last_tree_size(), 7);
    assert_eq!(state.last_root_hash(), root7);

    let snap7 = state.clone();

    // 1. OriginMismatch -> Err(WitnessError::OriginMismatch), state unchanged.
    let cp_other =
        make_verified_checkpoint(other_origin, 10, ref_mth(&all_leaves[..10]), &other_vk);
    assert_eq!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp_other, &[]),
        Err(WitnessError::OriginMismatch)
    );
    assert_eq!(state, snap7);

    // 1b. PolicyMismatch (same origin, different verified keyset) -> Err(WitnessError::PolicyMismatch).
    let cp_wrong_policy =
        make_verified_checkpoint(origin, 10, ref_mth(&all_leaves[..10]), &wrong_policy_vk);
    assert_eq!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp_wrong_policy, &[]),
        Err(WitnessError::PolicyMismatch)
    );
    assert_eq!(state, snap7);

    // 2. StaleTreeSize (7 -> 3) -> Err(WitnessError::StaleTreeSize), state unchanged.
    assert_eq!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp3, &[]),
        Err(WitnessError::StaleTreeSize)
    );
    assert_eq!(state, snap7);

    // 3. RootMismatchAtEqualSize (equivocation at size 7) -> Err(RootMismatchAtEqualSize), state unchanged.
    let mut equiv_root7 = root7;
    equiv_root7.0[0] ^= 0xFF;
    let cp7_equiv = make_verified_checkpoint(origin, 7, equiv_root7, &vk);
    assert_eq!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp7_equiv, &[]),
        Err(WitnessError::RootMismatchAtEqualSize)
    );
    assert_eq!(state, snap7);

    // 4. Equal size + equal root with non-empty proof -> Err, state unchanged.
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp7, &[root7]).is_err());
    assert_eq!(state, snap7);

    // 5. Equal size + equal root with empty proof -> Ok (idempotent).
    assert!(VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp7, &[]).is_ok());
    assert_eq!(state, snap7);

    // 6. Growth 7 -> 257 with tampered proof -> Err, state unchanged.
    let root257 = ref_mth(&all_leaves[..257]);
    let cp257 = make_verified_checkpoint(origin, 257, root257, &vk);
    let proof_7_257 = ref_cons_proof(&all_leaves[..257], 7);
    let mut bad_proof = proof_7_257.clone();
    bad_proof[0].0[0] ^= 0x01;
    assert!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp257, &bad_proof).is_err()
    );
    assert_eq!(state, snap7);

    // 7. Growth 7 -> 257 with honest proof -> Ok, state updated to (257, root257).
    assert!(
        VerifiedTlogCore::witness_advance(&TestSha256, &mut state, &cp257, &proof_7_257).is_ok()
    );
    assert_eq!(state.last_tree_size(), 257);
    assert_eq!(state.last_root_hash(), root257);
}
