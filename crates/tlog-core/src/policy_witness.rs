//! C2SP signed-note, checkpoint, verifier-key, `0x06` ML-DSA-44 cosignature policy,
//! and witness non-equivocation state transitions (`PolicyAndWitnessContract`, `T8b`, `T9`, `T10`).
//!
//! Proof architecture:
//! - Primitive codecs (UTF-8 + Go `unicode.IsSpace`, lowercase 8-char hex, canonical decimal `u64`,
//!   RFC 4648 §3.5 canonical Base64) are verified bidirectionally against the locked specs.
//! - Structural uniqueness lemmas prove that `spec_encode_vkey` and `spec_note_bytes` are injective
//!   over well-formed inputs (delimiters `+`, `\n\n`, `\n`, and ` ` cannot occur inside the
//!   preceding fields), discharging every `Err` universal quantifier directly.
//! - `verify_checkpoint_note` validates the policy key set, parses the unique well-formed
//!   `SignedCheckpoint`, checks origin/extensions/signatures, computes `spec_min_cosig_ts`,
//!   and seals the result in `VerifiedCheckpoint::new_verified`.
//! - `witness_advance` delegates `last_tree_size > 0` directly to `VerifiedTlogCore::verify_consistency`.

use crate::contract::*;
use crate::spec::*;
use crate::VerifiedTlogCore;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Basic byte / fixed-array / Vec helpers
// ---------------------------------------------------------------------------

fn bytes_eq(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a.len(),
            a.len() == b.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

fn hash32_eq(a: Hash32, b: Hash32) -> (r: bool)
    ensures
        r == (a == b),
{
    let mut i: usize = 0;
    while i < HASH_LEN
        invariant
            i <= HASH_LEN,
            forall|j: int| 0 <= j < i ==> a.0@[j] == b.0@[j],
        decreases HASH_LEN - i,
    {
        if a.0[i] != b.0[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a.0@ =~= b.0@);
        assert(a.0 == b.0);
    }
    true
}

fn key_id_eq(a: KeyId, b: KeyId) -> (r: bool)
    ensures
        r == (a == b),
{
    if a.0[0] == b.0[0] && a.0[1] == b.0[1] && a.0[2] == b.0[2] && a.0[3] == b.0[3] {
        proof {
            assert(a.0@ =~= b.0@);
            assert(a.0 == b.0);
        }
        true
    } else {
        false
    }
}

fn slice_to_vec(s: &[u8]) -> (v: Vec<u8>)
    ensures
        v@ == s@,
{
    let mut v: Vec<u8> = Vec::with_capacity(s.len());
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            v@ == s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        v.push(s[i]);
        i += 1;
    }
    proof {
        assert(v@ =~= s@);
    }
    v
}

fn push_slice(out: &mut Vec<u8>, s: &[u8])
    ensures
        final(out)@ == old(out)@ + s@,
{
    let ghost orig = out@;
    let mut i: usize = 0;
    while i < s.len()
        invariant
            i <= s.len(),
            out@ == orig + s@.subrange(0, i as int),
        decreases s.len() - i,
    {
        out.push(s[i]);
        proof {
            assert(out@ =~= orig + s@.subrange(0, (i + 1) as int));
        }
        i += 1;
    }
    proof {
        assert(out@ =~= orig + s@);
    }
}

fn push_u64_be(out: &mut Vec<u8>, x: u64)
    ensures
        final(out)@ == old(out)@ + spec_u64_be(x),
{
    let ghost orig = out@;
    out.push(((x / 0x100_0000_0000_0000u64) % 256u64) as u8);
    out.push(((x / 0x1_0000_0000_0000u64) % 256u64) as u8);
    out.push(((x / 0x100_0000_0000u64) % 256u64) as u8);
    out.push(((x / 0x1_0000_0000u64) % 256u64) as u8);
    out.push(((x / 0x100_0000u64) % 256u64) as u8);
    out.push(((x / 0x1_0000u64) % 256u64) as u8);
    out.push(((x / 256u64) % 256u64) as u8);
    out.push((x % 256u64) as u8);
    proof {
        assert(out@ =~= orig + spec_u64_be(x));
    }
}

fn read_be_u64_prefix(s: &[u8]) -> (v: u64)
    requires
        s@.len() >= 8,
    ensures
        v == spec_be_u64_of_prefix(s@),
{
    let t0: u64 = s[0] as u64;
    let t1: u64 = t0 * 256 + (s[1] as u64);
    let t2: u64 = t1 * 256 + (s[2] as u64);
    let t3: u64 = t2 * 256 + (s[3] as u64);
    let t4: u64 = t3 * 256 + (s[4] as u64);
    let t5: u64 = t4 * 256 + (s[5] as u64);
    let t6: u64 = t5 * 256 + (s[6] as u64);
    t6 * 256 + (s[7] as u64)
}

fn sig_type_byte(t: SignatureType) -> (b: u8)
    ensures
        b == spec_sig_type_byte(t),
{
    match t {
        SignatureType::Ed25519 => SIG_TYPE_ED25519,
        SignatureType::MlDsa44CheckpointCosig => SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG,
    }
}

fn compute_key_id<H: HashOracle>(
    hasher: &H,
    key_name: &[u8],
    sig_type: SignatureType,
    public_key: &[u8],
) -> (id: KeyId)
    ensures
        id == spec_key_id(key_name@, sig_type, public_key@),
{
    let mut buf: Vec<u8> = Vec::new();
    push_slice(&mut buf, key_name);
    buf.push(0x0Au8);
    buf.push(sig_type_byte(sig_type));
    push_slice(&mut buf, public_key);
    proof {
        assert(buf@ =~= key_name@ + seq![0x0Au8, spec_sig_type_byte(sig_type)] + public_key@);
    }
    let digest = hasher.sha256(buf.as_slice());
    KeyId([digest.0[0], digest.0[1], digest.0[2], digest.0[3]])
}

// ---------------------------------------------------------------------------
// UTF-8 + Go `unicode.IsSpace` validation
// ---------------------------------------------------------------------------

#[allow(clippy::manual_range_contains)]
fn unicode_is_space(cp: u32) -> (r: bool)
    ensures
        r == spec_unicode_is_space(cp),
{
    cp == 0x0009 || cp == 0x000A || cp == 0x000B || cp == 0x000C || cp == 0x000D || cp == 0x0020
        || cp == 0x0085 || cp == 0x00A0 || cp == 0x1680 || (0x2000 <= cp && cp <= 0x200A)
        || cp == 0x2028 || cp == 0x2029 || cp == 0x202F || cp == 0x205F || cp == 0x3000
}

spec fn spec_cp_key_name_ok(cp: u32) -> bool {
    cp >= 0x20 && cp != 0x2B && !spec_unicode_is_space(cp)
}

spec fn spec_utf8_all_key_name_ok(s: Seq<u8>) -> bool {
    match spec_utf8_chars(s) {
        Some(chars) => forall|i: int| 0 <= i < chars.len() ==> spec_cp_key_name_ok(chars[i]),
        None => false,
    }
}

spec fn spec_utf8_all_ext_ok(s: Seq<u8>) -> bool {
    match spec_utf8_chars(s) {
        Some(chars) => forall|i: int| 0 <= i < chars.len() ==> chars[i] >= 0x20,
        None => false,
    }
}

/// Decodes one UTF-8 scalar value starting at `s[pos]`.
#[allow(clippy::manual_range_contains)]
fn decode_utf8_step(s: &[u8], pos: usize) -> (out: Option<(u32, usize)>)
    requires
        pos < s@.len(),
    ensures
        match out {
            Some((cp, step)) => {
                let rem = s@.subrange(pos as int, s@.len() as int);
                1 <= step && pos + step <= s@.len()
                    && spec_utf8_chars(rem) == match spec_utf8_chars(
                        s@.subrange((pos + step) as int, s@.len() as int),
                    ) {
                        Some(rest) => Some(seq![cp] + rest),
                        None => None,
                    }
            },
            None => spec_utf8_chars(s@.subrange(pos as int, s@.len() as int)).is_none(),
        },
{
    let ghost rem = s@.subrange(pos as int, s@.len() as int);
    let len = s.len();
    let b0 = s[pos] as u32;
    assert(rem[0] as u32 == b0);
    if b0 < 0x80 {
        proof {
            assert(rem.drop_first() =~= s@.subrange((pos + 1) as int, len as int));
        }
        Some((b0, 1))
    } else if 0xC2 <= b0 && b0 <= 0xDF && len - pos >= 2 {
        let b1 = s[pos + 1] as u32;
        assert(rem[1] as u32 == b1);
        if 0x80 <= b1 && b1 <= 0xBF {
            let cp = (b0 - 0xC0) * 64 + (b1 - 0x80);
            proof {
                assert(rem.subrange(2, rem.len() as int) =~= s@.subrange((pos + 2) as int, len as int));
            }
            Some((cp, 2))
        } else {
            None
        }
    } else if 0xE0 <= b0 && b0 <= 0xEF && len - pos >= 3 {
        let b1 = s[pos + 1] as u32;
        let b2 = s[pos + 2] as u32;
        assert(rem[1] as u32 == b1);
        assert(rem[2] as u32 == b2);
        let valid_b1 = if b0 == 0xE0 {
            0xA0 <= b1 && b1 <= 0xBF
        } else if b0 == 0xED {
            0x80 <= b1 && b1 <= 0x9F
        } else {
            0x80 <= b1 && b1 <= 0xBF
        };
        if valid_b1 && 0x80 <= b2 && b2 <= 0xBF {
            let cp = (b0 - 0xE0) * 4096 + (b1 - 0x80) * 64 + (b2 - 0x80);
            proof {
                assert(rem.subrange(3, rem.len() as int) =~= s@.subrange((pos + 3) as int, len as int));
            }
            Some((cp, 3))
        } else {
            None
        }
    } else if 0xF0 <= b0 && b0 <= 0xF4 && len - pos >= 4 {
        let b1 = s[pos + 1] as u32;
        let b2 = s[pos + 2] as u32;
        let b3 = s[pos + 3] as u32;
        assert(rem[1] as u32 == b1);
        assert(rem[2] as u32 == b2);
        assert(rem[3] as u32 == b3);
        let valid_b1 = if b0 == 0xF0 {
            0x90 <= b1 && b1 <= 0xBF
        } else if b0 == 0xF4 {
            0x80 <= b1 && b1 <= 0x8F
        } else {
            0x80 <= b1 && b1 <= 0xBF
        };
        if valid_b1 && 0x80 <= b2 && b2 <= 0xBF && 0x80 <= b3 && b3 <= 0xBF {
            let cp = (b0 - 0xF0) * 262_144 + (b1 - 0x80) * 4096 + (b2 - 0x80) * 64 + (b3 - 0x80);
            proof {
                assert(rem.subrange(4, rem.len() as int) =~= s@.subrange((pos + 4) as int, len as int));
            }
            Some((cp, 4))
        } else {
            None
        }
    } else {
        None
    }
}

proof fn lemma_utf8_step_key_name(rem: Seq<u8>, tail: Seq<u8>, cp: u32)
    requires
        spec_utf8_chars(rem) == match spec_utf8_chars(tail) {
            Some(rest) => Some(seq![cp] + rest),
            None => None,
        },
    ensures
        spec_utf8_all_key_name_ok(rem) <==> (spec_cp_key_name_ok(cp) && spec_utf8_all_key_name_ok(tail)),
{
    match spec_utf8_chars(tail) {
        None => {},
        Some(rest) => {
            let full = spec_utf8_chars(rem).unwrap();
            assert(full == seq![cp] + rest);
            assert(full[0] == cp);
            assert forall|i: int| 0 <= i < rest.len() implies full[i + 1] == rest[i] by {}
            if spec_utf8_all_key_name_ok(rem) {
                assert(spec_cp_key_name_ok(full[0]));
                assert forall|i: int| 0 <= i < rest.len() implies spec_cp_key_name_ok(rest[i]) by {
                    assert(spec_cp_key_name_ok(full[i + 1]));
                }
            }
            if spec_cp_key_name_ok(cp) && spec_utf8_all_key_name_ok(tail) {
                assert forall|i: int| 0 <= i < full.len() implies spec_cp_key_name_ok(full[i]) by {
                    if i == 0 {
                        assert(full[0] == cp);
                    } else {
                        assert(full[i] == rest[i - 1]);
                    }
                }
            }
        },
    }
}

proof fn lemma_utf8_step_ext(rem: Seq<u8>, tail: Seq<u8>, cp: u32)
    requires
        spec_utf8_chars(rem) == match spec_utf8_chars(tail) {
            Some(rest) => Some(seq![cp] + rest),
            None => None,
        },
    ensures
        spec_utf8_all_ext_ok(rem) <==> (cp >= 0x20 && spec_utf8_all_ext_ok(tail)),
{
    match spec_utf8_chars(tail) {
        None => {},
        Some(rest) => {
            let full = spec_utf8_chars(rem).unwrap();
            assert(full == seq![cp] + rest);
            assert(full[0] == cp);
            assert forall|i: int| 0 <= i < rest.len() implies full[i + 1] == rest[i] by {}
            if spec_utf8_all_ext_ok(rem) {
                assert(full[0] >= 0x20);
                assert forall|i: int| 0 <= i < rest.len() implies rest[i] >= 0x20 by {
                    assert(full[i + 1] >= 0x20);
                }
            }
            if cp >= 0x20 && spec_utf8_all_ext_ok(tail) {
                assert forall|i: int| 0 <= i < full.len() implies full[i] >= 0x20 by {
                    if i == 0 {
                        assert(full[0] == cp);
                    } else {
                        assert(full[i] == rest[i - 1]);
                    }
                }
            }
        },
    }
}

fn validate_note_key_name(s: &[u8]) -> (res: Result<(), NoteError>)
    ensures
        res.is_ok() <==> spec_valid_note_key_name(s@),
{
    if s.is_empty() {
        return Err(NoteError::InvalidKeyName);
    }
    let mut pos: usize = 0;
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    while pos < s.len()
        invariant
            pos <= s.len(),
            spec_utf8_all_key_name_ok(s@) <==> spec_utf8_all_key_name_ok(
                s@.subrange(pos as int, s@.len() as int),
            ),
        decreases s.len() - pos,
    {
        match decode_utf8_step(s, pos) {
            None => {
                return Err(NoteError::InvalidUtf8);
            },
            Some((cp, step)) => {
                proof {
                    lemma_utf8_step_key_name(
                        s@.subrange(pos as int, s@.len() as int),
                        s@.subrange((pos + step) as int, s@.len() as int),
                        cp,
                    );
                }
                if cp < 0x20 {
                    return Err(NoteError::ControlCharacterForbidden);
                }
                if cp == 0x2B || unicode_is_space(cp) {
                    return Err(NoteError::InvalidKeyName);
                }
                pos += step;
            },
        }
    }
    proof {
        let empty = s@.subrange(s@.len() as int, s@.len() as int);
        assert(empty =~= Seq::<u8>::empty());
        assert(spec_utf8_chars(empty) == Some(Seq::<u32>::empty()));
        assert(spec_utf8_all_key_name_ok(empty));
    }
    Ok(())
}

/// Exactly the C2SP rule for log origins and cosigner names. Public so that callers can refuse a bad
/// name before writing anything.
pub fn validate_origin_or_cosigner_name(s: &[u8], is_origin: bool) -> (res: Result<(), NoteError>)
    ensures
        res.is_ok() <==> spec_valid_origin_or_cosigner_name(s@),
{
    if s.is_empty() {
        return Err(if is_origin { NoteError::InvalidOriginName } else { NoteError::InvalidKeyName });
    }
    if s.len() > MAX_ORIGIN_OR_COSIGNER_NAME_BYTES {
        return Err(
            if is_origin { NoteError::InvalidOriginName } else { NoteError::CosignerNameTooLong },
        );
    }
    match validate_note_key_name(s) {
        Ok(()) => Ok(()),
        Err(NoteError::InvalidKeyName) => {
            Err(if is_origin { NoteError::InvalidOriginName } else { NoteError::InvalidKeyName })
        },
        Err(e) => Err(e),
    }
}

fn validate_extension_line(s: &[u8]) -> (res: Result<(), NoteError>)
    ensures
        res.is_ok() <==> spec_valid_extension_line(s@),
{
    if s.is_empty() {
        return Err(NoteError::MalformedCheckpointBody);
    }
    let mut pos: usize = 0;
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
    }
    while pos < s.len()
        invariant
            pos <= s.len(),
            spec_utf8_all_ext_ok(s@) <==> spec_utf8_all_ext_ok(
                s@.subrange(pos as int, s@.len() as int),
            ),
        decreases s.len() - pos,
    {
        match decode_utf8_step(s, pos) {
            None => {
                return Err(NoteError::InvalidUtf8);
            },
            Some((cp, step)) => {
                proof {
                    lemma_utf8_step_ext(
                        s@.subrange(pos as int, s@.len() as int),
                        s@.subrange((pos + step) as int, s@.len() as int),
                        cp,
                    );
                }
                if cp < 0x20 {
                    return Err(NoteError::ControlCharacterForbidden);
                }
                pos += step;
            },
        }
    }
    proof {
        let empty = s@.subrange(s@.len() as int, s@.len() as int);
        assert(empty =~= Seq::<u8>::empty());
        assert(spec_utf8_chars(empty) == Some(Seq::<u32>::empty()));
        assert(spec_utf8_all_ext_ok(empty));
    }
    Ok(())
}

/// Any valid UTF-8 byte sequence whose decoded codepoints forbid ASCII byte `b < 0x80`
/// cannot contain `b` at any byte index (continuation bytes are always in `0x80..=0xBF`).
proof fn lemma_utf8_no_ascii_byte(s: Seq<u8>, b: u8)
    requires
        b < 0x80,
        spec_utf8_chars(s).is_some(),
        forall|i: int| 0 <= i < spec_utf8_chars(s).unwrap().len() ==> spec_utf8_chars(s).unwrap()[i] != b as u32,
    ensures
        forall|j: int| 0 <= j < s.len() ==> s[j] != b,
    decreases s.len(),
{
    if s.len() == 0 {
        return;
    }
    let b0 = s[0] as u32;
    let chars = spec_utf8_chars(s).unwrap();
    if b0 < 0x80 {
        let tail = s.drop_first();
        let rest = spec_utf8_chars(tail).unwrap();
        assert(chars == seq![b0] + rest);
        assert(chars[0] == b0);
        assert(s[0] != b);
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] != b as u32 by {
            assert(chars[i + 1] == rest[i]);
        }
        lemma_utf8_no_ascii_byte(tail, b);
        assert forall|j: int| 0 <= j < s.len() implies s[j] != b by {
            if j > 0 {
                assert(s[j] == tail[j - 1]);
            }
        }
    } else if 0xC2 <= b0 && b0 <= 0xDF && s.len() >= 2 {
        let tail = s.subrange(2, s.len() as int);
        let rest = spec_utf8_chars(tail).unwrap();
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] != b as u32 by {
            assert(chars[i + 1] == rest[i]);
        }
        lemma_utf8_no_ascii_byte(tail, b);
        assert forall|j: int| 0 <= j < s.len() implies s[j] != b by {
            if j >= 2 {
                assert(s[j] == tail[j - 2]);
            }
        }
    } else if 0xE0 <= b0 && b0 <= 0xEF && s.len() >= 3 {
        let tail = s.subrange(3, s.len() as int);
        let rest = spec_utf8_chars(tail).unwrap();
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] != b as u32 by {
            assert(chars[i + 1] == rest[i]);
        }
        lemma_utf8_no_ascii_byte(tail, b);
        assert forall|j: int| 0 <= j < s.len() implies s[j] != b by {
            if j >= 3 {
                assert(s[j] == tail[j - 3]);
            }
        }
    } else if 0xF0 <= b0 && b0 <= 0xF4 && s.len() >= 4 {
        let tail = s.subrange(4, s.len() as int);
        let rest = spec_utf8_chars(tail).unwrap();
        assert forall|i: int| 0 <= i < rest.len() implies rest[i] != b as u32 by {
            assert(chars[i + 1] == rest[i]);
        }
        lemma_utf8_no_ascii_byte(tail, b);
        assert forall|j: int| 0 <= j < s.len() implies s[j] != b by {
            if j >= 4 {
                assert(s[j] == tail[j - 4]);
            }
        }
    }
}

proof fn lemma_valid_key_name_no_delims(s: Seq<u8>)
    requires
        spec_valid_note_key_name(s),
    ensures
        s.len() >= 1,
        forall|j: int| 0 <= j < s.len() ==> s[j] != b'\n' && s[j] != b' ' && s[j] != b'+',
{
    let chars = spec_utf8_chars(s).unwrap();
    assert forall|i: int| 0 <= i < chars.len() implies chars[i] != b'\n' as u32
        && chars[i] != b' ' as u32 && chars[i] != b'+' as u32 by {
        assert(chars[i] >= 0x20 && chars[i] != 0x2B && !spec_unicode_is_space(chars[i]));
        assert(spec_unicode_is_space(0x0020));
    }
    lemma_utf8_no_ascii_byte(s, b'\n');
    lemma_utf8_no_ascii_byte(s, b' ');
    lemma_utf8_no_ascii_byte(s, b'+');
}

proof fn lemma_valid_ext_line_no_lf(s: Seq<u8>)
    requires
        spec_valid_extension_line(s),
    ensures
        s.len() >= 1,
        forall|j: int| 0 <= j < s.len() ==> s[j] != b'\n',
{
    let chars = spec_utf8_chars(s).unwrap();
    assert forall|i: int| 0 <= i < chars.len() implies chars[i] != b'\n' as u32 by {
        assert(chars[i] >= 0x20);
    }
    lemma_utf8_no_ascii_byte(s, b'\n');
}

// ---------------------------------------------------------------------------
// Lowercase 8-char hex codec (`spec_hex_key_id`)
// ---------------------------------------------------------------------------

spec fn spec_hex_val(b: u8) -> Option<nat> {
    if b'0' <= b && b <= b'9' {
        Some((b - b'0') as nat)
    } else if b'a' <= b && b <= b'f' {
        Some((b - b'a' + 10) as nat)
    } else {
        None
    }
}

#[allow(clippy::manual_range_contains)]
fn decode_hex_nibble(b: u8) -> (out: Option<u8>)
    ensures
        match out {
            Some(v) => v < 16 && spec_hex_nibble(v as nat) == b && spec_hex_val(b) == Some(v as nat),
            None => spec_hex_val(b).is_none() && (forall|v: nat| v < 16 ==> spec_hex_nibble(v) != b),
        },
{
    if b'0' <= b && b <= b'9' {
        Some(b - b'0')
    } else if b'a' <= b && b <= b'f' {
        Some(b - b'a' + 10)
    } else {
        None
    }
}

fn decode_hex_key_id(s: &[u8]) -> (out: Result<KeyId, NoteError>)
    ensures
        match out {
            Ok(id) => s@ == spec_hex_key_id(id),
            Err(_) => forall|id: KeyId| s@ != spec_hex_key_id(id),
        },
{
    if s.len() != 8 {
        return Err(NoteError::KeyIdMismatch);
    }
    let mut bytes: [u8; 4] = [0u8; 4];
    let mut i: usize = 0;
    while i < 4
        invariant
            i <= 4,
            s.len() == 8,
            forall|k: int| 0 <= k < i ==> {
                s@[2 * k] == spec_hex_nibble((bytes@[k] as nat) / 16)
                    && s@[2 * k + 1] == spec_hex_nibble((bytes@[k] as nat) % 16)
            },
        decreases 4 - i,
    {
        let hi = match decode_hex_nibble(s[2 * i]) {
            Some(v) => v,
            None => {
                proof {
                    assert forall|id: KeyId| s@ != spec_hex_key_id(id) by {
                        assert(spec_hex_key_id(id)[2 * (i as int)] == spec_hex_nibble((id.0[i as int] as nat) / 16));
                    }
                }
                return Err(NoteError::KeyIdMismatch);
            },
        };
        let lo = match decode_hex_nibble(s[2 * i + 1]) {
            Some(v) => v,
            None => {
                proof {
                    assert forall|id: KeyId| s@ != spec_hex_key_id(id) by {
                        assert(spec_hex_key_id(id)[2 * (i as int) + 1] == spec_hex_nibble((id.0[i as int] as nat) % 16));
                    }
                }
                return Err(NoteError::KeyIdMismatch);
            },
        };
        bytes[i] = hi * 16 + lo;
        i += 1;
    }
    let id = KeyId(bytes);
    proof {
        assert(s@ =~= spec_hex_key_id(id));
    }
    Ok(id)
}

proof fn lemma_hex_key_id_injective(a: KeyId, b: KeyId)
    requires
        spec_hex_key_id(a) == spec_hex_key_id(b),
    ensures
        a == b,
{
    let ha = spec_hex_key_id(a);
    let hb = spec_hex_key_id(b);
    assert forall|k: int| 0 <= k < 4 implies a.0[k] == b.0[k] by {
        assert(ha[2 * k] == hb[2 * k]);
        assert(ha[2 * k + 1] == hb[2 * k + 1]);
        assert((a.0[k] as nat) / 16 == (b.0[k] as nat) / 16);
        assert((a.0[k] as nat) % 16 == (b.0[k] as nat) % 16);
    }
    assert(a.0@ =~= b.0@);
    assert(a.0 == b.0);
}

// ---------------------------------------------------------------------------
// Canonical decimal `u64` codec (`spec_dec_nat`)
// ---------------------------------------------------------------------------

spec fn spec_dec_val(s: Seq<u8>) -> nat
    decreases s.len(),
{
    if s.len() == 0 {
        0
    } else {
        spec_dec_val(s.drop_last()) * 10 + (if b'0' <= s.last() && s.last() <= b'9' {
            (s.last() - b'0') as nat
        } else {
            0
        })
    }
}

proof fn lemma_dec_nat_props(n: nat)
    ensures
        spec_dec_nat(n).len() >= 1,
        forall|i: int| 0 <= i < spec_dec_nat(n).len() ==> b'0' <= #[trigger] spec_dec_nat(n)[i] <= b'9',
        n == 0 ==> spec_dec_nat(n) == seq![b'0'],
        n > 0 ==> spec_dec_nat(n)[0] != b'0',
        spec_dec_val(spec_dec_nat(n)) == n,
    decreases n,
{
    let s = spec_dec_nat(n);
    if n < 10 {
        assert(s == seq![(b'0' as nat + n) as u8]);
        assert(s.drop_last() =~= Seq::<u8>::empty());
        assert(spec_dec_val(Seq::<u8>::empty()) == 0);
        assert(s.last() == s[0]);
        assert(spec_dec_val(s) == n);
    } else {
        let p = spec_dec_nat((n / 10) as nat);
        lemma_dec_nat_props((n / 10) as nat);
        assert(s == p.push((b'0' as nat + (n % 10)) as u8));
        assert(s.drop_last() =~= p);
        assert(s[0] == p[0]);
        assert(s.last() == (b'0' as nat + (n % 10)) as u8);
    }
}

proof fn lemma_dec_val_pos(s: Seq<u8>)
    requires
        s.len() >= 1,
        b'1' <= s[0] && s[0] <= b'9',
    ensures
        spec_dec_val(s) >= 1,
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.last() == s[0]);
    } else {
        let p = s.drop_last();
        assert(p[0] == s[0]);
        lemma_dec_val_pos(p);
    }
}

proof fn lemma_dec_nat_from_digits(s: Seq<u8>)
    requires
        s.len() >= 1,
        forall|i: int| 0 <= i < s.len() ==> b'0' <= #[trigger] s[i] <= b'9',
        s.len() == 1 || s[0] != b'0',
    ensures
        spec_dec_nat(spec_dec_val(s)) == s,
    decreases s.len(),
{
    if s.len() == 1 {
        assert(s.drop_last() =~= Seq::<u8>::empty());
        assert(spec_dec_val(Seq::<u8>::empty()) == 0);
        assert(s.last() == s[0]);
        assert(spec_dec_val(s) == (s[0] - b'0') as nat);
        assert(spec_dec_nat(spec_dec_val(s)) =~= s);
    } else {
        let p = s.drop_last();
        assert(p[0] == s[0]);
        lemma_dec_val_pos(p);
        lemma_dec_nat_from_digits(p);
        let d = (s.last() - b'0') as nat;
        let v = spec_dec_val(p) * 10 + d;
        assert(v == spec_dec_val(s));
        assert(v >= 10);
        assert(v / 10 == spec_dec_val(p));
        assert(v % 10 == d);
        assert(spec_dec_nat(v) =~= p.push(s.last()));
        assert(p.push(s.last()) =~= s);
    }
}

proof fn lemma_dec_val_prefix_mono(s: Seq<u8>, k: int)
    requires
        0 <= k <= s.len(),
    ensures
        spec_dec_val(s.subrange(0, k)) <= spec_dec_val(s),
    decreases s.len() - k,
{
    if k == s.len() {
        assert(s.subrange(0, k) =~= s);
    } else {
        let p = s.drop_last();
        assert(p.subrange(0, k) =~= s.subrange(0, k));
        lemma_dec_val_prefix_mono(p, k);
    }
}

/// Decodes a canonical decimal: no sign, no leading zeros, no overflow.
#[allow(clippy::manual_range_contains)]
pub fn decode_dec_u64(s: &[u8]) -> (out: Result<u64, NoteError>)
    ensures
        match out {
            Ok(n) => s@ == spec_dec_nat(n as nat),
            Err(_) => forall|n: u64| s@ != spec_dec_nat(n as nat),
        },
{
    if s.is_empty() {
        proof {
            assert forall|n: u64| s@ != spec_dec_nat(n as nat) by {
                lemma_dec_nat_props(n as nat);
            }
        }
        return Err(NoteError::MalformedCheckpointBody);
    }
    if s.len() > 1 && s[0] == b'0' {
        proof {
            assert forall|n: u64| s@ != spec_dec_nat(n as nat) by {
                lemma_dec_nat_props(n as nat);
            }
        }
        return Err(NoteError::NonCanonicalInteger);
    }
    let mut acc: u64 = 0;
    let mut i: usize = 0;
    proof {
        assert(s@.subrange(0, 0) =~= Seq::<u8>::empty());
    }
    while i < s.len()
        invariant
            i <= s.len(),
            acc as nat == spec_dec_val(s@.subrange(0, i as int)),
            forall|j: int| 0 <= j < i ==> b'0' <= #[trigger] s@[j] <= b'9',
        decreases s.len() - i,
    {
        let b = s[i];
        if !(b'0' <= b && b <= b'9') {
            proof {
                assert forall|n: u64| s@ != spec_dec_nat(n as nat) by {
                    lemma_dec_nat_props(n as nat);
                    if s@ == spec_dec_nat(n as nat) {
                        assert(b'0' <= spec_dec_nat(n as nat)[i as int] <= b'9');
                    }
                }
            }
            return Err(NoteError::NonCanonicalInteger);
        }
        let d = (b - b'0') as u64;
        if acc > (u64::MAX - d) / 10 {
            proof {
                let p = s@.subrange(0, (i + 1) as int);
                assert(p.drop_last() =~= s@.subrange(0, i as int));
                assert(p.last() == b);
                assert(spec_dec_val(p) == (acc as nat) * 10 + (d as nat));
                assert(spec_dec_val(p) > u64::MAX as nat);
                lemma_dec_val_prefix_mono(s@, (i + 1) as int);
                assert(spec_dec_val(s@) > u64::MAX as nat);
                assert forall|n: u64| s@ != spec_dec_nat(n as nat) by {
                    lemma_dec_nat_props(n as nat);
                }
            }
            return Err(NoteError::NonCanonicalInteger);
        }
        acc = acc * 10 + d;
        proof {
            let p = s@.subrange(0, (i + 1) as int);
            assert(p.drop_last() =~= s@.subrange(0, i as int));
            assert(p.last() == b);
        }
        i += 1;
    }
    proof {
        assert(s@.subrange(0, s@.len() as int) =~= s@);
        lemma_dec_nat_from_digits(s@);
    }
    Ok(acc)
}

// ---------------------------------------------------------------------------
// Canonical RFC 4648 §3.5 standard Base64 codec (`spec_b64_encode`)
// ---------------------------------------------------------------------------

spec fn spec_b64_val(b: u8) -> Option<nat> {
    if b'A' <= b && b <= b'Z' {
        Some((b - b'A') as nat)
    } else if b'a' <= b && b <= b'z' {
        Some((b - b'a' + 26) as nat)
    } else if b'0' <= b && b <= b'9' {
        Some((b - b'0' + 52) as nat)
    } else if b == b'+' {
        Some(62)
    } else if b == b'/' {
        Some(63)
    } else {
        None
    }
}

#[allow(clippy::manual_range_contains)]
fn decode_b64_char(b: u8) -> (out: Option<u8>)
    ensures
        match out {
            Some(v) => v < 64 && spec_b64_char(v as nat) == b && spec_b64_val(b) == Some(v as nat),
            None => spec_b64_val(b).is_none(),
        },
{
    if b'A' <= b && b <= b'Z' {
        Some(b - b'A')
    } else if b'a' <= b && b <= b'z' {
        Some(b - b'a' + 26)
    } else if b'0' <= b && b <= b'9' {
        Some(b - b'0' + 52)
    } else if b == b'+' {
        Some(62)
    } else if b == b'/' {
        Some(63)
    } else {
        None
    }
}

proof fn lemma_b64_char_props(v: nat)
    requires
        v < 64,
    ensures
        spec_b64_val(spec_b64_char(v)) == Some(v),
        spec_b64_char(v) != b'=',
        spec_b64_char(v) != b'\n',
        spec_b64_char(v) != b' ',
{
}

proof fn lemma_b64_val_sound(b: u8, v: nat)
    requires
        spec_b64_val(b) == Some(v),
    ensures
        v < 64,
        spec_b64_char(v) == b,
        b != b'=',
{
}

spec fn spec_b64_decode(s: Seq<u8>) -> Option<Seq<u8>>
    decreases s.len(),
{
    if s.len() == 0 {
        Some(Seq::empty())
    } else if s.len() < 4 || s.len() % 4 != 0 {
        None
    } else if s.len() == 4 && s[2] == b'=' && s[3] == b'=' {
        match (spec_b64_val(s[0]), spec_b64_val(s[1])) {
            (Some(v0), Some(v1)) => {
                if v1 % 16 == 0 {
                    Some(seq![(v0 * 4 + v1 / 16) as u8])
                } else {
                    None
                }
            },
            _ => None,
        }
    } else if s.len() == 4 && s[3] == b'=' {
        match (spec_b64_val(s[0]), spec_b64_val(s[1]), spec_b64_val(s[2])) {
            (Some(v0), Some(v1), Some(v2)) => {
                if v2 % 4 == 0 {
                    Some(seq![(v0 * 4 + v1 / 16) as u8, ((v1 % 16) * 16 + v2 / 4) as u8])
                } else {
                    None
                }
            },
            _ => None,
        }
    } else {
        match (spec_b64_val(s[0]), spec_b64_val(s[1]), spec_b64_val(s[2]), spec_b64_val(s[3])) {
            (Some(v0), Some(v1), Some(v2), Some(v3)) => {
                match spec_b64_decode(s.subrange(4, s.len() as int)) {
                    Some(rest) => Some(
                        seq![
                            (v0 * 4 + v1 / 16) as u8,
                            ((v1 % 16) * 16 + v2 / 4) as u8,
                            ((v2 % 4) * 64 + v3) as u8,
                        ] + rest,
                    ),
                    None => None,
                }
            },
            _ => None,
        }
    }
}

proof fn lemma_b64_encode_props(raw: Seq<u8>)
    ensures
        spec_b64_encode(raw).len() % 4 == 0,
        raw.len() == 0 <==> spec_b64_encode(raw).len() == 0,
        forall|i: int| 0 <= i < spec_b64_encode(raw).len() ==> {
            spec_b64_encode(raw)[i] != b'\n' && spec_b64_encode(raw)[i] != b' '
        },
        spec_b64_decode(spec_b64_encode(raw)) == Some(raw),
    decreases raw.len(),
{
    let enc = spec_b64_encode(raw);
    if raw.len() == 0 {
        assert(enc =~= Seq::<u8>::empty());
    } else if raw.len() == 1 {
        let b0 = raw[0] as nat;
        lemma_b64_char_props(b0 / 4);
        lemma_b64_char_props((b0 % 4) * 16);
        assert(enc.len() == 4);
        assert(enc[2] == b'=' && enc[3] == b'=');
        assert(spec_b64_decode(enc).unwrap() =~= raw);
    } else if raw.len() == 2 {
        let b0 = raw[0] as nat;
        let b1 = raw[1] as nat;
        lemma_b64_char_props(b0 / 4);
        lemma_b64_char_props((b0 % 4) * 16 + b1 / 16);
        lemma_b64_char_props((b1 % 16) * 4);
        assert(enc.len() == 4);
        assert(enc[2] != b'=' && enc[3] == b'=');
        assert(spec_b64_decode(enc).unwrap() =~= raw);
    } else {
        let b0 = raw[0] as nat;
        let b1 = raw[1] as nat;
        let b2 = raw[2] as nat;
        lemma_b64_char_props(b0 / 4);
        lemma_b64_char_props((b0 % 4) * 16 + b1 / 16);
        lemma_b64_char_props((b1 % 16) * 4 + b2 / 64);
        lemma_b64_char_props(b2 % 64);
        let tail = raw.subrange(3, raw.len() as int);
        lemma_b64_encode_props(tail);
        let tail_enc = spec_b64_encode(tail);
        assert(enc.subrange(4, enc.len() as int) =~= tail_enc);
        assert(enc[2] != b'=' && enc[3] != b'=');
        assert(spec_b64_decode(enc).unwrap() =~= raw);
    }
}

proof fn lemma_b64_chunk1_roundtrip(v0: nat, v1: nat)
    requires
        v0 < 64,
        v1 < 64,
        v1 % 16 == 0,
    ensures
        ({
            let b0 = (v0 * 4 + v1 / 16) as u8 as nat;
            b0 / 4 == v0 && (b0 % 4) * 16 == v1
        }),
{
}

proof fn lemma_b64_chunk2_roundtrip(v0: nat, v1: nat, v2: nat)
    requires
        v0 < 64,
        v1 < 64,
        v2 < 64,
        v2 % 4 == 0,
    ensures
        ({
            let b0 = (v0 * 4 + v1 / 16) as u8 as nat;
            let b1 = ((v1 % 16) * 16 + v2 / 4) as u8 as nat;
            b0 / 4 == v0 && (b0 % 4) * 16 + b1 / 16 == v1 && (b1 % 16) * 4 == v2
        }),
{
}

proof fn lemma_b64_chunk3_roundtrip(v0: nat, v1: nat, v2: nat, v3: nat)
    requires
        v0 < 64,
        v1 < 64,
        v2 < 64,
        v3 < 64,
    ensures
        ({
            let b0 = (v0 * 4 + v1 / 16) as u8 as nat;
            let b1 = ((v1 % 16) * 16 + v2 / 4) as u8 as nat;
            let b2 = ((v2 % 4) * 64 + v3) as u8 as nat;
            b0 / 4 == v0 && (b0 % 4) * 16 + b1 / 16 == v1
                && (b1 % 16) * 4 + b2 / 64 == v2 && b2 % 64 == v3
        }),
{
}

proof fn lemma_b64_decode_roundtrip(s: Seq<u8>)
    requires
        spec_b64_decode(s).is_some(),
    ensures
        spec_b64_encode(spec_b64_decode(s).unwrap()) == s,
    decreases s.len(),
{
    let raw = spec_b64_decode(s).unwrap();
    if s.len() == 0 {
        assert(raw =~= Seq::<u8>::empty());
        assert(spec_b64_encode(raw) =~= s);
    } else if s.len() == 4 && s[2] == b'=' && s[3] == b'=' {
        let v0 = spec_b64_val(s[0]).unwrap();
        let v1 = spec_b64_val(s[1]).unwrap();
        lemma_b64_val_sound(s[0], v0);
        lemma_b64_val_sound(s[1], v1);
        lemma_b64_chunk1_roundtrip(v0, v1);
        assert(raw.len() == 1);
        assert(spec_b64_encode(raw) =~= s);
    } else if s.len() == 4 && s[3] == b'=' {
        let v0 = spec_b64_val(s[0]).unwrap();
        let v1 = spec_b64_val(s[1]).unwrap();
        let v2 = spec_b64_val(s[2]).unwrap();
        lemma_b64_val_sound(s[0], v0);
        lemma_b64_val_sound(s[1], v1);
        lemma_b64_val_sound(s[2], v2);
        lemma_b64_chunk2_roundtrip(v0, v1, v2);
        assert(raw.len() == 2);
        assert(spec_b64_encode(raw) =~= s);
    } else {
        let v0 = spec_b64_val(s[0]).unwrap();
        let v1 = spec_b64_val(s[1]).unwrap();
        let v2 = spec_b64_val(s[2]).unwrap();
        let v3 = spec_b64_val(s[3]).unwrap();
        lemma_b64_val_sound(s[0], v0);
        lemma_b64_val_sound(s[1], v1);
        lemma_b64_val_sound(s[2], v2);
        lemma_b64_val_sound(s[3], v3);
        lemma_b64_chunk3_roundtrip(v0, v1, v2, v3);
        let tail_s = s.subrange(4, s.len() as int);
        lemma_b64_decode_roundtrip(tail_s);
        let rest = spec_b64_decode(tail_s).unwrap();
        assert(raw.len() == 3 + rest.len());
        assert(raw.subrange(3, raw.len() as int) =~= rest);
        let enc_head = seq![
            spec_b64_char((raw[0] as nat) / 4),
            spec_b64_char(((raw[0] as nat) % 4) * 16 + (raw[1] as nat) / 16),
            spec_b64_char(((raw[1] as nat) % 16) * 4 + (raw[2] as nat) / 64),
            spec_b64_char((raw[2] as nat) % 64),
        ];
        assert(enc_head =~= s.subrange(0, 4));
        assert(spec_b64_encode(raw) == enc_head + spec_b64_encode(rest));
        assert(spec_b64_encode(raw) =~= s);
    }
}

proof fn lemma_b64_none_not_in_image(s: Seq<u8>)
    requires
        spec_b64_decode(s).is_none(),
    ensures
        forall|raw: Seq<u8>| s != spec_b64_encode(raw),
{
    assert forall|raw: Seq<u8>| s != spec_b64_encode(raw) by {
        lemma_b64_encode_props(raw);
    }
}

fn b64_decode_quad_into(
    c0: u8,
    c1: u8,
    c2: u8,
    c3: u8,
    is_last: bool,
    out: &mut Vec<u8>,
    Ghost(rem): Ghost<Seq<u8>>,
) -> (res: Result<(), NoteError>)
    requires
        rem.len() >= 4,
        rem.len() % 4 == 0,
        is_last == (rem.len() == 4),
        rem[0] == c0 && rem[1] == c1 && rem[2] == c2 && rem[3] == c3,
    ensures
        match res {
            Ok(()) => {
                final(out)@.len() >= old(out)@.len()
                    && final(out)@.subrange(0, old(out)@.len() as int) == old(out)@
                    && match spec_b64_decode(rem.subrange(4, rem.len() as int)) {
                        Some(r) => spec_b64_decode(rem) == Some(
                            final(out)@.subrange(old(out)@.len() as int, final(out)@.len() as int) + r,
                        ),
                        None => spec_b64_decode(rem).is_none(),
                    }
            },
            Err(_) => spec_b64_decode(rem).is_none(),
        },
{
    let ghost prev_out = out@;
    let ghost next_rem = rem.subrange(4, rem.len() as int);
    if is_last && c2 == b'=' && c3 == b'=' {
        let v0 = decode_b64_char(c0).ok_or(NoteError::NonCanonicalBase64)?;
        let v1 = decode_b64_char(c1).ok_or(NoteError::NonCanonicalBase64)?;
        if v1 % 16 != 0 {
            return Err(NoteError::NonCanonicalBase64);
        }
        out.push(v0 * 4 + v1 / 16);
        proof {
            assert(next_rem =~= Seq::<u8>::empty());
            assert(spec_b64_decode(next_rem) == Some(Seq::<u8>::empty()));
            assert(out@.subrange(0, prev_out.len() as int) =~= prev_out);
            let added = out@.subrange(prev_out.len() as int, out@.len() as int);
            assert(added =~= seq![(v0 * 4 + v1 / 16) as u8]);
            assert(added + Seq::<u8>::empty() =~= added);
        }
        Ok(())
    } else if is_last && c3 == b'=' {
        let v0 = decode_b64_char(c0).ok_or(NoteError::NonCanonicalBase64)?;
        let v1 = decode_b64_char(c1).ok_or(NoteError::NonCanonicalBase64)?;
        let v2 = decode_b64_char(c2).ok_or(NoteError::NonCanonicalBase64)?;
        if v2 % 4 != 0 {
            return Err(NoteError::NonCanonicalBase64);
        }
        out.push(v0 * 4 + v1 / 16);
        out.push((v1 % 16) * 16 + v2 / 4);
        proof {
            assert(next_rem =~= Seq::<u8>::empty());
            assert(spec_b64_decode(next_rem) == Some(Seq::<u8>::empty()));
            assert(out@.subrange(0, prev_out.len() as int) =~= prev_out);
            let added = out@.subrange(prev_out.len() as int, out@.len() as int);
            assert(added =~= seq![(v0 * 4 + v1 / 16) as u8, ((v1 % 16) * 16 + v2 / 4) as u8]);
            assert(added + Seq::<u8>::empty() =~= added);
        }
        Ok(())
    } else {
        let v0 = decode_b64_char(c0).ok_or(NoteError::NonCanonicalBase64)?;
        let v1 = decode_b64_char(c1).ok_or(NoteError::NonCanonicalBase64)?;
        let v2 = decode_b64_char(c2).ok_or(NoteError::NonCanonicalBase64)?;
        let v3 = decode_b64_char(c3).ok_or(NoteError::NonCanonicalBase64)?;
        out.push(v0 * 4 + v1 / 16);
        out.push((v1 % 16) * 16 + v2 / 4);
        out.push((v2 % 4) * 64 + v3);
        proof {
            assert(out@.subrange(0, prev_out.len() as int) =~= prev_out);
            let added = out@.subrange(prev_out.len() as int, out@.len() as int);
            assert(added =~= seq![
                (v0 * 4 + v1 / 16) as u8,
                ((v1 % 16) * 16 + v2 / 4) as u8,
                ((v2 % 4) * 64 + v3) as u8,
            ]);
        }
        Ok(())
    }
}

/// Decodes canonical standard base64 with padding.
#[allow(clippy::manual_is_multiple_of)]
pub fn b64_decode(s: &[u8]) -> (out: Result<Vec<u8>, NoteError>)
    ensures
        match out {
            Ok(raw) => s@ == spec_b64_encode(raw@),
            Err(_) => forall|raw: Seq<u8>| s@ != spec_b64_encode(raw),
        },
{
    let len = s.len();
    if len % 4 != 0 {
        proof {
            lemma_b64_none_not_in_image(s@);
        }
        return Err(NoteError::NonCanonicalBase64);
    }
    let mut out: Vec<u8> = Vec::with_capacity((len / 4) * 3);
    let mut pos: usize = 0;
    proof {
        assert(s@.subrange(0, len as int) =~= s@);
    }
    while pos < len
        invariant
            pos <= len,
            len == s@.len(),
            pos % 4 == 0,
            len % 4 == 0,
            spec_b64_decode(s@) == match spec_b64_decode(s@.subrange(pos as int, len as int)) {
                Some(r) => Some(out@ + r),
                None => None,
            },
        decreases len - pos,
    {
        let ghost rem = s@.subrange(pos as int, len as int);
        let ghost next_rem = s@.subrange((pos + 4) as int, len as int);
        let ghost prev_out = out@;
        proof {
            assert(rem[0] == s@[pos as int]);
            assert(rem[1] == s@[(pos + 1) as int]);
            assert(rem[2] == s@[(pos + 2) as int]);
            assert(rem[3] == s@[(pos + 3) as int]);
            assert(rem.subrange(4, rem.len() as int) =~= next_rem);
        }
        if let Err(e) = b64_decode_quad_into(
            s[pos],
            s[pos + 1],
            s[pos + 2],
            s[pos + 3],
            pos + 4 == len,
            &mut out,
            Ghost(rem),
        ) {
            proof {
                lemma_b64_none_not_in_image(s@);
            }
            return Err(e);
        }
        proof {
            let added = out@.subrange(prev_out.len() as int, out@.len() as int);
            assert(out@ =~= prev_out + added);
            match spec_b64_decode(next_rem) {
                Some(r) => {
                    assert(prev_out + (added + r) =~= out@ + r);
                },
                None => {},
            }
        }
        pos += 4;
    }
    proof {
        let empty = s@.subrange(len as int, len as int);
        assert(empty =~= Seq::<u8>::empty());
        assert(spec_b64_decode(empty) == Some(Seq::<u8>::empty()));
        assert(out@ + Seq::<u8>::empty() =~= out@);
        assert(spec_b64_decode(s@) == Some(out@));
        lemma_b64_decode_roundtrip(s@);
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Delimiter search & line-splitting helpers with uniqueness proofs
// ---------------------------------------------------------------------------

fn find_byte(s: &[u8], start: usize, needle: u8) -> (out: Option<usize>)
    requires
        start <= s@.len(),
    ensures
        match out {
            Some(idx) => {
                start <= idx < s@.len()
                    && s@[idx as int] == needle
                    && forall|j: int| start as int <= j < idx ==> s@[j] != needle
            },
            None => forall|j: int| start as int <= j < s@.len() ==> s@[j] != needle,
        },
{
    let mut i: usize = start;
    while i < s.len()
        invariant
            start <= i <= s.len(),
            forall|j: int| start as int <= j < i ==> s@[j] != needle,
        decreases s.len() - i,
    {
        if s[i] == needle {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn find_blank_line(s: &[u8]) -> (out: Option<usize>)
    ensures
        match out {
            Some(idx) => {
                idx + 1 < s@.len()
                    && s@[idx as int] == b'\n'
                    && s@[idx as int + 1] == b'\n'
                    && forall|j: int| 0 <= j < idx ==> !(#[trigger] s@[j] == b'\n' && s@[j + 1] == b'\n')
            },
            None => forall|j: int| 0 <= j < s@.len() - 1 ==> !(#[trigger] s@[j] == b'\n' && s@[j + 1] == b'\n'),
        },
{
    if s.len() < 2 {
        return None;
    }
    let mut i: usize = 0;
    let limit = s.len() - 1;
    while i < limit
        invariant
            i <= limit,
            limit == s@.len() - 1,
            forall|j: int| 0 <= j < i ==> !(#[trigger] s@[j] == b'\n' && s@[j + 1] == b'\n'),
        decreases limit - i,
    {
        if s[i] == b'\n' && s[i + 1] == b'\n' {
            return Some(i);
        }
        i += 1;
    }
    None
}

proof fn lemma_encode_lines_append(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    ensures
        spec_encode_extension_lines(a + b)
            == spec_encode_extension_lines(a) + spec_encode_extension_lines(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
        assert(spec_encode_extension_lines(a) =~= Seq::<u8>::empty());
    } else {
        let a_tail = a.drop_first();
        assert((a + b)[0] == a[0]);
        assert((a + b).drop_first() =~= a_tail + b);
        lemma_encode_lines_append(a_tail, b);
        assert(spec_encode_extension_lines(a + b) =~= spec_encode_extension_lines(a) + spec_encode_extension_lines(b));
    }
}

proof fn lemma_encode_lines_injective(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    requires
        spec_encode_extension_lines(a) == spec_encode_extension_lines(b),
        forall|i: int, j: int| 0 <= i < a.len() && 0 <= j < a[i].len() ==> a[i][j] != b'\n',
        forall|i: int, j: int| 0 <= i < b.len() && 0 <= j < b[i].len() ==> b[i][j] != b'\n',
    ensures
        a == b,
    decreases a.len(),
{
    let ea = spec_encode_extension_lines(a);
    let eb = spec_encode_extension_lines(b);
    if a.len() == 0 {
        if b.len() > 0 {
            assert(eb.len() >= 1);
            assert(ea.len() == 0);
        }
        assert(a =~= b);
    } else if b.len() == 0 {
        assert(ea.len() >= 1);
        assert(eb.len() == 0);
    } else {
        let a0 = a[0];
        let b0 = b[0];
        assert(ea == a0 + seq![b'\n'] + spec_encode_extension_lines(a.drop_first()));
        assert(eb == b0 + seq![b'\n'] + spec_encode_extension_lines(b.drop_first()));
        assert(ea[a0.len() as int] == b'\n');
        assert(eb[b0.len() as int] == b'\n');
        if a0.len() < b0.len() {
            assert(eb[a0.len() as int] == b0[a0.len() as int]);
            assert(b0[a0.len() as int] != b'\n');
        }
        if b0.len() < a0.len() {
            assert(ea[b0.len() as int] == a0[b0.len() as int]);
            assert(a0[b0.len() as int] != b'\n');
        }
        assert(a0.len() == b0.len());
        assert(a0 =~= b0) by {
            assert forall|j: int| 0 <= j < a0.len() implies a0[j] == b0[j] by {
                assert(ea[j] == a0[j]);
                assert(eb[j] == b0[j]);
            }
        }
        let rest_a = spec_encode_extension_lines(a.drop_first());
        let rest_b = spec_encode_extension_lines(b.drop_first());
        assert(rest_a =~= rest_b) by {
            let off = a0.len() + 1;
            assert(ea.len() == off + rest_a.len());
            assert(eb.len() == off + rest_b.len());
            assert forall|j: int| 0 <= j < rest_a.len() implies rest_a[j] == rest_b[j] by {
                assert(ea[off + j] == rest_a[j]);
                assert(eb[off + j] == rest_b[j]);
            }
        }
        let da = a.drop_first();
        let db = b.drop_first();
        assert forall|i: int, j: int| 0 <= i < da.len() && 0 <= j < da[i].len() implies da[i][j] != b'\n' by {
            assert(da[i] == a[i + 1]);
        }
        assert forall|i: int, j: int| 0 <= i < db.len() && 0 <= j < db[i].len() implies db[i][j] != b'\n' by {
            assert(db[i] == b[i + 1]);
        }
        lemma_encode_lines_injective(da, db);
        assert(a.len() == b.len());
        assert forall|i: int| 0 <= i < a.len() implies a[i] == b[i] by {
            if i == 0 {
                assert(a[0] == a0 && b[0] == b0);
            } else {
                assert(a[i] == da[i - 1]);
                assert(b[i] == db[i - 1]);
            }
        }
        assert(a =~= b);
    }
}

/// Splits a `\n`-terminated byte slice into its constituent lines (without `\n`).
/// Fails iff the slice does not end with `\n` (or is empty when `require_nonempty`).
fn split_lf_lines(s: &[u8], err: NoteError) -> (out: Result<Vec<Vec<u8>>, NoteError>)
    ensures
        match out {
            Ok(lines) => {
                let ls = lines@.map_values(|v: Vec<u8>| v@);
                s@ == spec_encode_extension_lines(ls)
                    && (forall|i: int, j: int|
                        0 <= i < ls.len() && 0 <= j < ls[i].len() ==> ls[i][j] != b'\n')
            },
            Err(_) => {
                s@.len() > 0 && s@[s@.len() - 1] != b'\n'
            },
        },
{
    let len = s.len();
    if len == 0 {
        let empty: Vec<Vec<u8>> = Vec::new();
        proof {
            let ls = empty@.map_values(|v: Vec<u8>| v@);
            assert(ls =~= Seq::<Seq<u8>>::empty());
            assert(s@ =~= spec_encode_extension_lines(ls));
        }
        return Ok(empty);
    }
    if s[len - 1] != b'\n' {
        return Err(err);
    }
    let mut lines: Vec<Vec<u8>> = Vec::new();
    let mut pos: usize = 0;
    while pos < len
        invariant
            pos <= len,
            len == s@.len(),
            s@[len - 1] == b'\n',
            spec_encode_extension_lines(lines@.map_values(|v: Vec<u8>| v@)) == s@.subrange(0, pos as int),
            forall|i: int, j: int|
                0 <= i < lines@.len() && 0 <= j < lines@[i]@.len() ==> lines@[i]@[j] != b'\n',
        decreases len - pos,
    {
        let lf = match find_byte(s, pos, b'\n') {
            Some(idx) => idx,
            None => {
                // Unreachable since `s[len - 1] == b'\n'` and `pos < len`.
                assert(s@[len - 1] == b'\n');
                return Err(err);
            },
        };
        let line = slice_to_vec(&s[pos..lf]);
        let ghost old_ls = lines@.map_values(|v: Vec<u8>| v@);
        lines.push(line);
        proof {
            let new_ls = lines@.map_values(|v: Vec<u8>| v@);
            let single = seq![s@.subrange(pos as int, lf as int)];
            assert(new_ls =~= old_ls + single);
            lemma_encode_lines_append(old_ls, single);
            assert(single.drop_first() =~= Seq::<Seq<u8>>::empty());
            reveal_with_fuel(spec_encode_extension_lines, 2);
            assert(spec_encode_extension_lines(single) =~= s@.subrange(pos as int, lf as int) + seq![b'\n']);
            assert(s@.subrange(0, (lf + 1) as int) =~= s@.subrange(0, pos as int) + s@.subrange(pos as int, lf as int) + seq![b'\n']);
        }
        pos = lf + 1;
    }
    proof {
        assert(s@.subrange(0, len as int) =~= s@);
    }
    Ok(lines)
}

// ---------------------------------------------------------------------------
// Structural lemmas for `spec_checkpoint_text`, `spec_encode_signature_lines`, `spec_note_bytes`
// ---------------------------------------------------------------------------

proof fn lemma_encode_lines_no_double_lf(lines: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < lines.len() ==> lines[i].len() >= 1,
        forall|i: int, j: int| 0 <= i < lines.len() && 0 <= j < lines[i].len() ==> lines[i][j] != b'\n',
    ensures
        lines.len() == 0 ==> spec_encode_extension_lines(lines).len() == 0,
        lines.len() >= 1 ==> {
            let t = spec_encode_extension_lines(lines);
            t.len() >= 2 && t[0] != b'\n' && t[t.len() - 1] == b'\n'
                && forall|k: int| 0 <= k < t.len() - 1 ==> !(#[trigger] t[k] == b'\n' && t[k + 1] == b'\n')
        },
    decreases lines.len(),
{
    if lines.len() == 0 {
        return;
    }
    let h = lines[0];
    let tail = lines.drop_first();
    assert forall|i: int| 0 <= i < tail.len() implies tail[i].len() >= 1 by {
        assert(tail[i] == lines[i + 1]);
    }
    assert forall|i: int, j: int| 0 <= i < tail.len() && 0 <= j < tail[i].len() implies tail[i][j] != b'\n' by {
        assert(tail[i] == lines[i + 1]);
    }
    lemma_encode_lines_no_double_lf(tail);
    let t = spec_encode_extension_lines(lines);
    let et = spec_encode_extension_lines(tail);
    assert(t == h + seq![b'\n'] + et);
    assert(t[0] == h[0]);
    if tail.len() == 0 {
        assert(t.len() == h.len() + 1);
        assert(t[t.len() - 1] == b'\n');
        assert forall|k: int| 0 <= k < t.len() - 1 implies !(#[trigger] t[k] == b'\n' && t[k + 1] == b'\n') by {
            assert(t[k] == h[k]);
        }
    } else {
        assert(t[t.len() - 1] == et[et.len() - 1]);
        assert forall|k: int| 0 <= k < t.len() - 1 implies !(#[trigger] t[k] == b'\n' && t[k + 1] == b'\n') by {
            if k < h.len() {
                assert(t[k] == h[k]);
            } else if k == h.len() {
                assert(t[k + 1] == et[0]);
            } else {
                let off = k - h.len() - 1;
                assert(t[k] == et[off]);
                assert(t[k + 1] == et[off + 1]);
            }
        }
    }
}

spec fn spec_body_lines(body: CheckpointBody) -> Seq<Seq<u8>> {
    seq![body.origin@, spec_dec_nat(body.tree_size as nat), spec_b64_encode(body.root_hash.0@)]
        + body.extension_lines@.map_values(|l: Vec<u8>| l@)
}

proof fn lemma_checkpoint_text_as_lines(body: CheckpointBody)
    requires
        spec_valid_origin_or_cosigner_name(body.origin@),
        forall|i: int| 0 <= i < body.extension_lines.len() ==> spec_valid_extension_line(body.extension_lines[i]@),
    ensures
        spec_checkpoint_text(body) == spec_encode_extension_lines(spec_body_lines(body)),
        forall|i: int| 0 <= i < spec_body_lines(body).len() ==> spec_body_lines(body)[i].len() >= 1,
        forall|i: int, j: int|
            0 <= i < spec_body_lines(body).len() && 0 <= j < spec_body_lines(body)[i].len()
                ==> spec_body_lines(body)[i][j] != b'\n',
        spec_checkpoint_text(body).len() >= 2,
        spec_checkpoint_text(body)[spec_checkpoint_text(body).len() - 1] == b'\n',
        forall|k: int|
            0 <= k < spec_checkpoint_text(body).len() - 1
                ==> !(#[trigger] spec_checkpoint_text(body)[k] == b'\n' && spec_checkpoint_text(body)[k + 1] == b'\n'),
{
    let bl = spec_body_lines(body);
    let hdr = seq![body.origin@, spec_dec_nat(body.tree_size as nat), spec_b64_encode(body.root_hash.0@)];
    let exts = body.extension_lines@.map_values(|l: Vec<u8>| l@);
    lemma_encode_lines_append(hdr, exts);
    reveal_with_fuel(spec_encode_extension_lines, 4);
    assert(spec_encode_extension_lines(hdr) =~= body.origin@ + seq![b'\n'] + spec_dec_nat(body.tree_size as nat)
        + seq![b'\n'] + spec_b64_encode(body.root_hash.0@) + seq![b'\n']);
    assert(spec_checkpoint_text(body) =~= spec_encode_extension_lines(bl));

    lemma_valid_key_name_no_delims(body.origin@);
    lemma_dec_nat_props(body.tree_size as nat);
    lemma_b64_encode_props(body.root_hash.0@);
    assert(body.root_hash.0@.len() == 32);

    assert forall|i: int| 0 <= i < bl.len() implies bl[i].len() >= 1
        && (forall|j: int| 0 <= j < bl[i].len() ==> bl[i][j] != b'\n') by {
        if i == 0 {
            assert(bl[0] == body.origin@);
        } else if i == 1 {
            assert(bl[1] == spec_dec_nat(body.tree_size as nat));
        } else if i == 2 {
            assert(bl[2] == spec_b64_encode(body.root_hash.0@));
        } else {
            assert(bl[i] == body.extension_lines[i - 3]@);
            lemma_valid_ext_line_no_lf(body.extension_lines[i - 3]@);
        }
    }
    lemma_encode_lines_no_double_lf(bl);
}

spec fn spec_sig_line_content(sig: SignatureLine) -> Seq<u8> {
    SIGNATURE_LINE_PREFIX@ + sig.key_name@ + seq![b' '] + spec_b64_encode(sig.key_id.0@ + sig.payload@)
}

proof fn lemma_sig_lines_as_lines(sigs: Seq<SignatureLine>)
    requires
        forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@),
    ensures
        spec_encode_signature_lines(sigs) == spec_encode_extension_lines(
            sigs.map_values(|sig: SignatureLine| spec_sig_line_content(sig)),
        ),
        forall|i: int, j: int|
            0 <= i < sigs.len() && 0 <= j < spec_sig_line_content(sigs[i]).len()
                ==> spec_sig_line_content(sigs[i])[j] != b'\n',
        sigs.len() >= 1 ==> {
            let e = spec_encode_signature_lines(sigs);
            e.len() >= 1 && e[e.len() - 1] == b'\n'
        },
    decreases sigs.len(),
{
    let contents = sigs.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
    if sigs.len() == 0 {
        assert(contents =~= Seq::<Seq<u8>>::empty());
        return;
    }
    let tail = sigs.drop_first();
    assert forall|i: int| 0 <= i < tail.len() implies spec_valid_note_key_name(tail[i].key_name@) by {
        assert(tail[i] == sigs[i + 1]);
    }
    lemma_sig_lines_as_lines(tail);
    assert(contents[0] == spec_sig_line_content(sigs[0]));
    assert(contents.drop_first() =~= tail.map_values(|sig: SignatureLine| spec_sig_line_content(sig)));
    assert(spec_encode_signature_line(sigs[0]) =~= contents[0] + seq![b'\n']);
    assert(spec_encode_signature_lines(sigs) =~= spec_encode_extension_lines(contents));

    assert forall|i: int, j: int|
        0 <= i < sigs.len() && 0 <= j < spec_sig_line_content(sigs[i]).len()
        implies spec_sig_line_content(sigs[i])[j] != b'\n' by {
        lemma_valid_key_name_no_delims(sigs[i].key_name@);
        lemma_b64_encode_props(sigs[i].key_id.0@ + sigs[i].payload@);
    }
    let e = spec_encode_signature_lines(sigs);
    if tail.len() == 0 {
        assert(e =~= contents[0] + seq![b'\n']);
    } else {
        let et = spec_encode_signature_lines(tail);
        assert(e[e.len() - 1] == et[et.len() - 1]);
    }
}

proof fn lemma_note_blank_line(cp: SignedCheckpoint)
    requires
        spec_note_wf(cp),
    ensures
        ({
            let s = spec_note_bytes(cp);
            let t = spec_checkpoint_text(cp.body);
            let sep = t.len() - 1;
            sep + 1 < s.len()
                && s[sep] == b'\n'
                && s[sep + 1] == b'\n'
                && (forall|j: int| 0 <= j < sep ==> !(#[trigger] s[j] == b'\n' && s[j + 1] == b'\n'))
                && s.subrange(0, sep + 1) == t
                && s.subrange(sep + 2, s.len() as int) == spec_encode_signature_lines(cp.signatures@)
        }),
{
    lemma_checkpoint_text_as_lines(cp.body);
    let s = spec_note_bytes(cp);
    let t = spec_checkpoint_text(cp.body);
    let sigs = spec_encode_signature_lines(cp.signatures@);
    let sep = t.len() - 1;
    assert(s == t + seq![b'\n'] + sigs);
    assert(s[sep] == t[sep]);
    assert(s[sep + 1] == b'\n');
    assert forall|j: int| 0 <= j < sep implies !(#[trigger] s[j] == b'\n' && s[j + 1] == b'\n') by {
        assert(s[j] == t[j]);
        assert(s[j + 1] == t[j + 1]);
    }
    assert(s.subrange(0, sep + 1) =~= t);
    assert(s.subrange(sep + 2, s.len() as int) =~= sigs);
}

// ---------------------------------------------------------------------------
// View-extensional equality for `SignedCheckpoint` (immune to `Vec` capacity)
// ---------------------------------------------------------------------------

spec fn spec_sig_eq(a: SignatureLine, b: SignatureLine) -> bool {
    a.key_name@ == b.key_name@ && a.key_id == b.key_id && a.payload@ == b.payload@
}

spec fn spec_body_eq(a: CheckpointBody, b: CheckpointBody) -> bool {
    a.origin@ == b.origin@
        && a.tree_size == b.tree_size
        && a.root_hash == b.root_hash
        && a.extension_lines@.len() == b.extension_lines@.len()
        && (forall|i: int|
            0 <= i < a.extension_lines@.len() ==> a.extension_lines@[i]@ == b.extension_lines@[i]@)
}

spec fn spec_cp_eq(a: SignedCheckpoint, b: SignedCheckpoint) -> bool {
    spec_body_eq(a.body, b.body)
        && a.signatures@.len() == b.signatures@.len()
        && (forall|i: int| 0 <= i < a.signatures@.len() ==> spec_sig_eq(a.signatures@[i], b.signatures@[i]))
}

proof fn lemma_cp_eq_policy_accepts(
    a: SignedCheckpoint,
    b: SignedCheckpoint,
    expected_origin: Seq<u8>,
    required_vkeys: Seq<VerifierKey>,
)
    requires
        spec_cp_eq(a, b),
    ensures
        spec_checkpoint_text(a.body) == spec_checkpoint_text(b.body),
        spec_policy_accepts(a, expected_origin, required_vkeys)
            == spec_policy_accepts(b, expected_origin, required_vkeys),
{
    assert(a.body.extension_lines@.map_values(|l: Vec<u8>| l@) =~= b.body.extension_lines@.map_values(|l: Vec<u8>| l@));
    assert(spec_checkpoint_text(a.body) =~= spec_checkpoint_text(b.body));
    assert forall|vk: VerifierKey| spec_vkey_satisfied(a, vk) == spec_vkey_satisfied(b, vk) by {
        assert forall|s: int| 0 <= s < a.signatures@.len() implies (
            spec_line_matches_vkey(a.signatures@[s], vk) == spec_line_matches_vkey(b.signatures@[s], vk)
                && spec_line_verifies_vkey(a, a.signatures@[s], vk)
                    == spec_line_verifies_vkey(b, b.signatures@[s], vk)
        ) by {
            assert(spec_sig_eq(a.signatures@[s], b.signatures@[s]));
        }
        if spec_vkey_satisfied(a, vk) {
            let s = choose|s: int|
                0 <= s < a.signatures@.len()
                    && spec_line_matches_vkey(a.signatures@[s], vk)
                    && spec_line_verifies_vkey(a, a.signatures@[s], vk);
            assert(spec_line_matches_vkey(b.signatures@[s], vk)
                && spec_line_verifies_vkey(b, b.signatures@[s], vk));
        }
        if spec_vkey_satisfied(b, vk) {
            let s = choose|s: int|
                0 <= s < b.signatures@.len()
                    && spec_line_matches_vkey(b.signatures@[s], vk)
                    && spec_line_verifies_vkey(b, b.signatures@[s], vk);
            assert(spec_line_matches_vkey(a.signatures@[s], vk)
                && spec_line_verifies_vkey(a, a.signatures@[s], vk));
        }
    }
}

proof fn lemma_body_injective(a: CheckpointBody, b: CheckpointBody)
    requires
        spec_checkpoint_text(a) == spec_checkpoint_text(b),
        spec_valid_origin_or_cosigner_name(a.origin@),
        forall|i: int| 0 <= i < a.extension_lines.len() ==> spec_valid_extension_line(a.extension_lines[i]@),
        spec_valid_origin_or_cosigner_name(b.origin@),
        forall|i: int| 0 <= i < b.extension_lines.len() ==> spec_valid_extension_line(b.extension_lines[i]@),
    ensures
        spec_body_eq(a, b),
{
    lemma_checkpoint_text_as_lines(a);
    lemma_checkpoint_text_as_lines(b);
    lemma_encode_lines_injective(spec_body_lines(a), spec_body_lines(b));
    let la = spec_body_lines(a);
    let lb = spec_body_lines(b);
    assert(la[0] == lb[0]);
    assert(la[1] == lb[1]);
    assert(la[2] == lb[2]);
    lemma_dec_nat_props(a.tree_size as nat);
    lemma_dec_nat_props(b.tree_size as nat);
    assert(a.tree_size == b.tree_size);
    lemma_b64_encode_props(a.root_hash.0@);
    lemma_b64_encode_props(b.root_hash.0@);
    assert(a.root_hash.0@ == b.root_hash.0@);
    assert(a.root_hash.0 == b.root_hash.0);
    assert(a.root_hash == b.root_hash);
    assert(a.extension_lines@.len() == b.extension_lines@.len());
    assert forall|i: int| 0 <= i < a.extension_lines@.len() implies a.extension_lines@[i]@ == b.extension_lines@[i]@ by {
        assert(la[i + 3] == lb[i + 3]);
    }
}

proof fn lemma_sig_line_injective(a: SignatureLine, b: SignatureLine)
    requires
        spec_sig_line_content(a) == spec_sig_line_content(b),
        spec_valid_note_key_name(a.key_name@),
        spec_valid_note_key_name(b.key_name@),
    ensures
        spec_sig_eq(a, b),
{
    let ca = spec_sig_line_content(a);
    let cb = spec_sig_line_content(b);
    lemma_valid_key_name_no_delims(a.key_name@);
    lemma_valid_key_name_no_delims(b.key_name@);
    let na = a.key_name@.len() as int;
    let nb = b.key_name@.len() as int;
    assert(ca[4 + na] == b' ');
    assert(cb[4 + nb] == b' ');
    if na < nb {
        assert(cb[4 + na] == b.key_name@[na]);
    }
    if nb < na {
        assert(ca[4 + nb] == a.key_name@[nb]);
    }
    assert(na == nb);
    assert(a.key_name@ =~= b.key_name@) by {
        assert forall|j: int| 0 <= j < na implies a.key_name@[j] == b.key_name@[j] by {
            assert(ca[4 + j] == a.key_name@[j]);
            assert(cb[4 + j] == b.key_name@[j]);
        }
    }
    let b64a = spec_b64_encode(a.key_id.0@ + a.payload@);
    let b64b = spec_b64_encode(b.key_id.0@ + b.payload@);
    assert(b64a =~= b64b) by {
        let off = 4 + na + 1;
        assert(ca.len() == off + b64a.len());
        assert(cb.len() == off + b64b.len());
        assert forall|j: int| 0 <= j < b64a.len() implies b64a[j] == b64b[j] by {
            assert(ca[off + j] == b64a[j]);
            assert(cb[off + j] == b64b[j]);
        }
    }
    lemma_b64_encode_props(a.key_id.0@ + a.payload@);
    lemma_b64_encode_props(b.key_id.0@ + b.payload@);
    let ra = a.key_id.0@ + a.payload@;
    let rb = b.key_id.0@ + b.payload@;
    assert(ra == rb);
    assert(a.key_id.0@ =~= b.key_id.0@) by {
        assert forall|j: int| 0 <= j < 4 implies a.key_id.0@[j] == b.key_id.0@[j] by {
            assert(ra[j] == a.key_id.0@[j]);
            assert(rb[j] == b.key_id.0@[j]);
        }
    }
    assert(a.key_id.0 == b.key_id.0);
    assert(a.key_id == b.key_id);
    assert(a.payload@ =~= b.payload@) by {
        assert forall|j: int| 0 <= j < a.payload@.len() implies a.payload@[j] == b.payload@[j] by {
            assert(ra[4 + j] == a.payload@[j]);
            assert(rb[4 + j] == b.payload@[j]);
        }
    }
}

proof fn lemma_note_bytes_injective(a: SignedCheckpoint, b: SignedCheckpoint)
    requires
        spec_note_bytes(a) == spec_note_bytes(b),
        spec_note_wf(a),
        spec_note_wf(b),
    ensures
        spec_cp_eq(a, b),
{
    lemma_note_blank_line(a);
    lemma_note_blank_line(b);
    let s = spec_note_bytes(a);
    let ta = spec_checkpoint_text(a.body);
    let tb = spec_checkpoint_text(b.body);
    let sa = ta.len() - 1;
    let sb = tb.len() - 1;
    if sa < sb {
        assert(!(s[sa] == b'\n' && s[sa + 1] == b'\n'));
    }
    if sb < sa {
        assert(!(s[sb] == b'\n' && s[sb + 1] == b'\n'));
    }
    assert(sa == sb);
    assert(ta == tb);
    lemma_body_injective(a.body, b.body);

    let es_a = spec_encode_signature_lines(a.signatures@);
    let es_b = spec_encode_signature_lines(b.signatures@);
    assert(es_a == es_b);
    lemma_sig_lines_as_lines(a.signatures@);
    lemma_sig_lines_as_lines(b.signatures@);
    let ca = a.signatures@.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
    let cb = b.signatures@.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
    lemma_encode_lines_injective(ca, cb);
    assert(a.signatures@.len() == b.signatures@.len());
    assert forall|i: int| 0 <= i < a.signatures@.len() implies spec_sig_eq(a.signatures@[i], b.signatures@[i]) by {
        assert(ca[i] == cb[i]);
        lemma_sig_line_injective(a.signatures@[i], b.signatures@[i]);
    }
}

// ---------------------------------------------------------------------------
// Checkpoint body & signature-block parsers
// ---------------------------------------------------------------------------

fn parse_checkpoint_body(body_bytes: &[u8]) -> (out: Result<CheckpointBody, NoteError>)
    ensures
        match out {
            Ok(body) => {
                body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))
            },
            Err(_) => {
                forall|body: CheckpointBody|
                    !(body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@)))
            },
        },
{
    let lines = match split_lf_lines(body_bytes, NoteError::MalformedCheckpointBody) {
        Ok(ls) => ls,
        Err(e) => {
            proof {
                assert forall|body: CheckpointBody|
                    !(body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                    if spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))
                    {
                        lemma_checkpoint_text_as_lines(body);
                    }
                }
            }
            return Err(e);
        },
    };
    let ghost ls = lines@.map_values(|v: Vec<u8>| v@);
    if lines.len() < 3 {
        proof {
            assert forall|body: CheckpointBody|
                !(body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                if body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))
                {
                    lemma_checkpoint_text_as_lines(body);
                    lemma_encode_lines_injective(ls, spec_body_lines(body));
                }
            }
        }
        return Err(NoteError::MalformedCheckpointBody);
    }

    if let Err(e) = validate_origin_or_cosigner_name(lines[0].as_slice(), true) {
        proof {
            assert forall|body: CheckpointBody|
                !(body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                if body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))
                {
                    lemma_checkpoint_text_as_lines(body);
                    lemma_encode_lines_injective(ls, spec_body_lines(body));
                    assert(ls[0] == spec_body_lines(body)[0]);
                }
            }
        }
        return Err(e);
    }

    let tree_size = match decode_dec_u64(lines[1].as_slice()) {
        Ok(n) => n,
        Err(e) => {
            proof {
                assert forall|body: CheckpointBody|
                    !(body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                    if body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))
                    {
                        lemma_checkpoint_text_as_lines(body);
                        lemma_encode_lines_injective(ls, spec_body_lines(body));
                        assert(ls[1] == spec_body_lines(body)[1]);
                    }
                }
            }
            return Err(e);
        },
    };

    let root_vec = match b64_decode(lines[2].as_slice()) {
        Ok(v) => v,
        Err(e) => {
            proof {
                assert forall|body: CheckpointBody|
                    !(body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                    if body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))
                    {
                        lemma_checkpoint_text_as_lines(body);
                        lemma_encode_lines_injective(ls, spec_body_lines(body));
                        assert(ls[2] == spec_body_lines(body)[2]);
                    }
                }
            }
            return Err(e);
        },
    };
    if root_vec.len() != HASH_LEN {
        proof {
            assert forall|body: CheckpointBody|
                !(body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                if body_bytes@ == spec_checkpoint_text(body)
                    && spec_valid_origin_or_cosigner_name(body.origin@)
                    && (forall|i: int|
                        0 <= i < body.extension_lines.len()
                            ==> spec_valid_extension_line(body.extension_lines[i]@))
                {
                    lemma_checkpoint_text_as_lines(body);
                    lemma_encode_lines_injective(ls, spec_body_lines(body));
                    assert(ls[2] == spec_body_lines(body)[2]);
                    lemma_b64_encode_props(root_vec@);
                    lemma_b64_encode_props(body.root_hash.0@);
                }
            }
        }
        return Err(NoteError::InvalidRootHashLength);
    }

    let mut hash_arr: [u8; 32] = [0u8; 32];
    let mut hi: usize = 0;
    while hi < HASH_LEN
        invariant
            hi <= HASH_LEN,
            root_vec@.len() == HASH_LEN,
            forall|j: int| 0 <= j < hi ==> hash_arr@[j] == root_vec@[j],
        decreases HASH_LEN - hi,
    {
        hash_arr[hi] = root_vec[hi];
        hi += 1;
    }
    let root_hash = Hash32(hash_arr);
    proof {
        assert(root_hash.0@ =~= root_vec@);
    }

    let mut ext_lines: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 3;
    while k < lines.len()
        invariant
            3 <= k <= lines.len(),
            ls == lines@.map_values(|v: Vec<u8>| v@),
            body_bytes@ == spec_encode_extension_lines(ls),
            forall|p: int, q: int| 0 <= p < ls.len() && 0 <= q < ls[p].len() ==> ls[p][q] != b'\n',
            ext_lines@.len() == k - 3,
            forall|j: int| 0 <= j < ext_lines@.len() ==> {
                ext_lines@[j]@ == lines@[j + 3]@ && spec_valid_extension_line(ext_lines@[j]@)
            },
        decreases lines.len() - k,
    {
        if let Err(e) = validate_extension_line(lines[k].as_slice()) {
            proof {
                assert forall|body: CheckpointBody|
                    !(body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))) by {
                    if body_bytes@ == spec_checkpoint_text(body)
                        && spec_valid_origin_or_cosigner_name(body.origin@)
                        && (forall|i: int|
                            0 <= i < body.extension_lines.len()
                                ==> spec_valid_extension_line(body.extension_lines[i]@))
                    {
                        lemma_checkpoint_text_as_lines(body);
                        lemma_encode_lines_injective(ls, spec_body_lines(body));
                        assert(ls[k as int] == spec_body_lines(body)[k as int]);
                        assert(body.extension_lines[(k - 3) as int]@ == ls[k as int]);
                    }
                }
            }
            return Err(e);
        }
        ext_lines.push(slice_to_vec(lines[k].as_slice()));
        k += 1;
    }

    let origin = slice_to_vec(lines[0].as_slice());
    let body = CheckpointBody {
        origin,
        tree_size,
        root_hash,
        extension_lines: ext_lines,
    };
    proof {
        lemma_checkpoint_text_as_lines(body);
        assert(spec_body_lines(body) =~= ls);
    }
    Ok(body)
}

fn parse_one_signature_line(line: &[u8]) -> (out: Result<SignatureLine, NoteError>)
    ensures
        match out {
            Ok(sig) => {
                line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@)
            },
            Err(_) => {
                forall|sig: SignatureLine|
                    !(line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@))
            },
        },
{
    if line.len() < 4 || line[0] != SIGNATURE_LINE_PREFIX[0] || line[1] != SIGNATURE_LINE_PREFIX[1]
        || line[2] != SIGNATURE_LINE_PREFIX[2] || line[3] != SIGNATURE_LINE_PREFIX[3]
    {
        proof {
            assert forall|sig: SignatureLine|
                !(line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@)) by {
                let c = spec_sig_line_content(sig);
                assert(c.len() >= 4);
                assert(c[0] == SIGNATURE_LINE_PREFIX[0]);
                assert(c[1] == SIGNATURE_LINE_PREFIX[1]);
                assert(c[2] == SIGNATURE_LINE_PREFIX[2]);
                assert(c[3] == SIGNATURE_LINE_PREFIX[3]);
            }
        }
        return Err(NoteError::MalformedSignatureLine);
    }
    let sp = match find_byte(line, 4, b' ') {
        Some(idx) => idx,
        None => {
            proof {
                assert forall|sig: SignatureLine|
                    !(line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@)) by {
                    let c = spec_sig_line_content(sig);
                    assert(c[4 + sig.key_name@.len() as int] == b' ');
                }
            }
            return Err(NoteError::MalformedSignatureLine);
        },
    };
    let name_slice = &line[4..sp];
    let b64_slice = &line[sp + 1..];

    proof {
        assert forall|sig: SignatureLine|
            (line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@))
            implies (sp == 4 + sig.key_name@.len() && name_slice@ == sig.key_name@
                && b64_slice@ == spec_b64_encode(sig.key_id.0@ + sig.payload@)) by {
            if line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@) {
                lemma_valid_key_name_no_delims(sig.key_name@);
                let c = spec_sig_line_content(sig);
                let n = sig.key_name@.len() as int;
                assert(c[4 + n] == b' ');
                if sp < 4 + n {
                    assert(c[sp as int] == sig.key_name@[(sp - 4) as int]);
                }
                if sp > 4 + n {
                    assert(line@[4 + n] != b' ');
                }
                assert(sp == 4 + n);
                assert(name_slice@ =~= sig.key_name@);
                assert(b64_slice@ =~= spec_b64_encode(sig.key_id.0@ + sig.payload@));
            }
        }
    }

    validate_note_key_name(name_slice)?;
    let decoded = match b64_decode(b64_slice) {
        Ok(v) => v,
        Err(e) => {
            return Err(e);
        },
    };
    if decoded.len() < KEY_ID_LEN {
        proof {
            assert forall|sig: SignatureLine|
                !(line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@)) by {
                if line@ == spec_sig_line_content(sig) && spec_valid_note_key_name(sig.key_name@) {
                    lemma_b64_encode_props(decoded@);
                    lemma_b64_encode_props(sig.key_id.0@ + sig.payload@);
                }
            }
        }
        return Err(NoteError::MalformedSignatureLine);
    }
    let key_id = KeyId([decoded[0], decoded[1], decoded[2], decoded[3]]);
    let key_name = slice_to_vec(name_slice);
    let payload = slice_to_vec(&decoded[4..]);
    let sig = SignatureLine {
        key_name,
        key_id,
        payload,
    };
    proof {
        assert(sig.key_id.0@ + sig.payload@ =~= decoded@);
        assert(line@ =~= spec_sig_line_content(sig));
    }
    Ok(sig)
}

fn parse_signature_block(sig_bytes: &[u8]) -> (out: Result<Vec<SignatureLine>, NoteError>)
    ensures
        match out {
            Ok(sigs) => {
                sig_bytes@ == spec_encode_signature_lines(sigs@)
                    && 1 <= sigs@.len() && sigs@.len() <= MAX_SIGNATURES
                    && (forall|i: int| 0 <= i < sigs@.len() ==> spec_valid_note_key_name(sigs@[i].key_name@))
                    && (forall|i: int, j: int|
                        0 <= i < j < sigs@.len()
                            ==> !(sigs@[i].key_name@ == sigs@[j].key_name@ && sigs@[i].key_id == sigs@[j].key_id))
            },
            Err(_) => {
                forall|sigs: Seq<SignatureLine>|
                    !(sig_bytes@ == spec_encode_signature_lines(sigs)
                        && 1 <= sigs.len() && sigs.len() <= MAX_SIGNATURES
                        && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))
                        && (forall|i: int, j: int|
                            0 <= i < j < sigs.len()
                                ==> !(sigs[i].key_name@ == sigs[j].key_name@ && sigs[i].key_id == sigs[j].key_id)))
            },
        },
{
    let raw_lines = match split_lf_lines(sig_bytes, NoteError::MalformedSignatureLine) {
        Ok(ls) => ls,
        Err(e) => {
            proof {
                assert forall|sigs: Seq<SignatureLine>|
                    !(sig_bytes@ == spec_encode_signature_lines(sigs)
                        && 1 <= sigs.len() && sigs.len() <= MAX_SIGNATURES
                        && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))) by {
                    if sigs.len() >= 1
                        && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))
                    {
                        lemma_sig_lines_as_lines(sigs);
                    }
                }
            }
            return Err(e);
        },
    };
    let ghost ls = raw_lines@.map_values(|v: Vec<u8>| v@);
    if raw_lines.is_empty() {
        proof {
            assert forall|sigs: Seq<SignatureLine>|
                !(sig_bytes@ == spec_encode_signature_lines(sigs)
                    && 1 <= sigs.len()
                    && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))) by {
                if sig_bytes@ == spec_encode_signature_lines(sigs) && sigs.len() >= 1
                    && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))
                {
                    lemma_sig_lines_as_lines(sigs);
                    let cs = sigs.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
                    lemma_encode_lines_injective(ls, cs);
                }
            }
        }
        return Err(NoteError::MalformedSignatureLine);
    }
    if raw_lines.len() > MAX_SIGNATURES {
        proof {
            assert forall|sigs: Seq<SignatureLine>|
                !(sig_bytes@ == spec_encode_signature_lines(sigs)
                    && 1 <= sigs.len() && sigs.len() <= MAX_SIGNATURES
                    && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))) by {
                if sig_bytes@ == spec_encode_signature_lines(sigs)
                    && 1 <= sigs.len() && sigs.len() <= MAX_SIGNATURES
                    && (forall|i: int| 0 <= i < sigs.len() ==> spec_valid_note_key_name(sigs[i].key_name@))
                {
                    lemma_sig_lines_as_lines(sigs);
                    let cs = sigs.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
                    lemma_encode_lines_injective(ls, cs);
                }
            }
        }
        return Err(NoteError::TooManySignatures);
    }

    let mut sigs: Vec<SignatureLine> = Vec::with_capacity(raw_lines.len());
    let mut i: usize = 0;
    while i < raw_lines.len()
        invariant
            i <= raw_lines.len(),
            ls == raw_lines@.map_values(|v: Vec<u8>| v@),
            sig_bytes@ == spec_encode_extension_lines(ls),
            forall|p: int, q: int| 0 <= p < ls.len() && 0 <= q < ls[p].len() ==> ls[p][q] != b'\n',
            sigs@.len() == i,
            forall|k: int| 0 <= k < i ==> {
                raw_lines@[k]@ == spec_sig_line_content(sigs@[k])
                    && spec_valid_note_key_name(sigs@[k].key_name@)
            },
        decreases raw_lines.len() - i,
    {
        let sig = match parse_one_signature_line(raw_lines[i].as_slice()) {
            Ok(s) => s,
            Err(e) => {
                proof {
                    assert forall|sigs2: Seq<SignatureLine>|
                        !(sig_bytes@ == spec_encode_signature_lines(sigs2)
                            && 1 <= sigs2.len() && sigs2.len() <= MAX_SIGNATURES
                            && (forall|k: int| 0 <= k < sigs2.len() ==> spec_valid_note_key_name(sigs2[k].key_name@))) by {
                        if sig_bytes@ == spec_encode_signature_lines(sigs2)
                            && 1 <= sigs2.len() && sigs2.len() <= MAX_SIGNATURES
                            && (forall|k: int| 0 <= k < sigs2.len() ==> spec_valid_note_key_name(sigs2[k].key_name@))
                        {
                            lemma_sig_lines_as_lines(sigs2);
                            let cs = sigs2.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
                            lemma_encode_lines_injective(ls, cs);
                            assert(ls[i as int] == cs[i as int]);
                        }
                    }
                }
                return Err(e);
            },
        };
        sigs.push(sig);
        i += 1;
    }

    // Check duplicate (key_name, key_id) identities.
    let mut a: usize = 0;
    while a < sigs.len()
        invariant
            a <= sigs.len(),
            sigs@.len() == raw_lines@.len(),
            ls == raw_lines@.map_values(|v: Vec<u8>| v@),
            sig_bytes@ == spec_encode_extension_lines(ls),
            forall|p: int, q: int| 0 <= p < ls.len() && 0 <= q < ls[p].len() ==> ls[p][q] != b'\n',
            forall|k: int| 0 <= k < sigs@.len() ==> {
                raw_lines@[k]@ == spec_sig_line_content(sigs@[k])
                    && spec_valid_note_key_name(sigs@[k].key_name@)
            },
            forall|p: int, q: int|
                0 <= p < a && p < q < sigs@.len()
                    ==> !(sigs@[p].key_name@ == sigs@[q].key_name@ && sigs@[p].key_id == sigs@[q].key_id),
        decreases sigs.len() - a,
    {
        let mut b: usize = a + 1;
        while b < sigs.len()
            invariant
                a < sigs.len(),
                a + 1 <= b <= sigs.len(),
                sigs@.len() == raw_lines@.len(),
                ls == raw_lines@.map_values(|v: Vec<u8>| v@),
                sig_bytes@ == spec_encode_extension_lines(ls),
                forall|p: int, q: int| 0 <= p < ls.len() && 0 <= q < ls[p].len() ==> ls[p][q] != b'\n',
                forall|k: int| 0 <= k < sigs@.len() ==> {
                    raw_lines@[k]@ == spec_sig_line_content(sigs@[k])
                        && spec_valid_note_key_name(sigs@[k].key_name@)
                },
                forall|q: int|
                    a < q < b
                        ==> !(sigs@[a as int].key_name@ == sigs@[q].key_name@
                            && sigs@[a as int].key_id == sigs@[q].key_id),
            decreases sigs.len() - b,
        {
            if bytes_eq(sigs[a].key_name.as_slice(), sigs[b].key_name.as_slice())
                && key_id_eq(sigs[a].key_id, sigs[b].key_id)
            {
                proof {
                    assert forall|sigs2: Seq<SignatureLine>|
                        !(sig_bytes@ == spec_encode_signature_lines(sigs2)
                            && 1 <= sigs2.len() && sigs2.len() <= MAX_SIGNATURES
                            && (forall|k: int| 0 <= k < sigs2.len() ==> spec_valid_note_key_name(sigs2[k].key_name@))
                            && (forall|p: int, q: int|
                                0 <= p < q < sigs2.len()
                                    ==> !(sigs2[p].key_name@ == sigs2[q].key_name@
                                        && sigs2[p].key_id == sigs2[q].key_id))) by {
                        if sig_bytes@ == spec_encode_signature_lines(sigs2)
                            && 1 <= sigs2.len() && sigs2.len() <= MAX_SIGNATURES
                            && (forall|k: int| 0 <= k < sigs2.len() ==> spec_valid_note_key_name(sigs2[k].key_name@))
                        {
                            lemma_sig_lines_as_lines(sigs2);
                            let cs = sigs2.map_values(|sig: SignatureLine| spec_sig_line_content(sig));
                            lemma_encode_lines_injective(ls, cs);
                            assert(cs[a as int] == spec_sig_line_content(sigs@[a as int]));
                            assert(cs[b as int] == spec_sig_line_content(sigs@[b as int]));
                            lemma_sig_line_injective(sigs@[a as int], sigs2[a as int]);
                            lemma_sig_line_injective(sigs@[b as int], sigs2[b as int]);
                            assert(sigs2[a as int].key_name@ == sigs2[b as int].key_name@
                                && sigs2[a as int].key_id == sigs2[b as int].key_id);
                        }
                    }
                }
                return Err(NoteError::DuplicateKeyIdentity);
            }
            b += 1;
        }
        a += 1;
    }

    proof {
        lemma_sig_lines_as_lines(sigs@);
        assert(sigs@.map_values(|sig: SignatureLine| spec_sig_line_content(sig)) =~= ls);
    }
    Ok(sigs)
}

fn parse_signed_checkpoint(raw_note: &[u8]) -> (out: Result<(SignedCheckpoint, usize), NoteError>)
    ensures
        match out {
            Ok((cp, body_len)) => {
                raw_note@ == spec_note_bytes(cp)
                    && spec_note_wf(cp)
                    && body_len <= raw_note@.len()
                    && raw_note@.subrange(0, body_len as int) == spec_checkpoint_text(cp.body)
                    && (forall|cp2: SignedCheckpoint|
                        (raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)) ==> spec_cp_eq(cp, cp2))
            },
            Err(_) => {
                forall|cp: SignedCheckpoint| !(raw_note@ == spec_note_bytes(cp) && spec_note_wf(cp))
            },
        },
{
    if raw_note.len() > MAX_NOTE_BYTES {
        return Err(NoteError::NoteTooLarge);
    }
    let sep = match find_blank_line(raw_note) {
        Some(idx) => idx,
        None => {
            proof {
                assert forall|cp: SignedCheckpoint|
                    !(raw_note@ == spec_note_bytes(cp) && spec_note_wf(cp)) by {
                    if raw_note@ == spec_note_bytes(cp) && spec_note_wf(cp) {
                        lemma_note_blank_line(cp);
                    }
                }
            }
            return Err(NoteError::MissingSeparator);
        },
    };
    let body_len = sep + 1;
    let body_slice = &raw_note[0..body_len];
    let sig_slice = &raw_note[sep + 2..];

    proof {
        assert forall|cp: SignedCheckpoint|
            (raw_note@ == spec_note_bytes(cp) && spec_note_wf(cp))
            implies (body_slice@ == spec_checkpoint_text(cp.body)
                && sig_slice@ == spec_encode_signature_lines(cp.signatures@)) by {
            if raw_note@ == spec_note_bytes(cp) && spec_note_wf(cp) {
                lemma_note_blank_line(cp);
                let t = spec_checkpoint_text(cp.body);
                let t_sep = t.len() - 1;
                if sep < t_sep {
                    assert(!(raw_note@[sep as int] == b'\n' && raw_note@[sep as int + 1] == b'\n'));
                }
                if t_sep < sep {
                    assert(!(raw_note@[t_sep] == b'\n' && raw_note@[t_sep + 1] == b'\n'));
                }
                assert(sep as int == t_sep);
                assert(body_slice@ =~= raw_note@.subrange(0, t_sep + 1));
                assert(sig_slice@ =~= raw_note@.subrange(t_sep + 2, raw_note@.len() as int));
            }
        }
    }

    let body = parse_checkpoint_body(body_slice)?;
    let signatures = parse_signature_block(sig_slice)?;
    let cp = SignedCheckpoint { body, signatures };
    proof {
        assert(raw_note@ =~= body_slice@ + seq![b'\n'] + sig_slice@);
        assert(raw_note@ == spec_note_bytes(cp));
        assert(spec_note_wf(cp));
        assert forall|cp2: SignedCheckpoint|
            (raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)) implies spec_cp_eq(cp, cp2) by {
            lemma_note_bytes_injective(cp, cp2);
        }
    }
    Ok((cp, body_len))
}

// ---------------------------------------------------------------------------
// Policy key validation & `spec_min_cosig_ts` computation
// ---------------------------------------------------------------------------

fn validate_policy_vkeys<H: HashOracle>(hasher: &H, required_vkeys: &[VerifierKey]) -> (out: Result<(), NoteError>)
    ensures
        out.is_ok() <==> spec_policy_vkeys_wf(required_vkeys@),
{
    if required_vkeys.is_empty() {
        return Err(NoteError::RequiredKeyMissing);
    }
    let mut i: usize = 0;
    while i < required_vkeys.len()
        invariant
            i <= required_vkeys.len(),
            forall|k: int| 0 <= k < i ==> spec_vkey_wf(required_vkeys@[k]),
        decreases required_vkeys.len() - i,
    {
        let vk = &required_vkeys[i];
        match vk.sig_type {
            SignatureType::Ed25519 => {
                validate_note_key_name(vk.key_name.as_slice())?;
                if vk.public_key.len() != ED25519_PUBLIC_KEY_LEN {
                    return Err(NoteError::InvalidPublicKeyLength);
                }
            },
            SignatureType::MlDsa44CheckpointCosig => {
                validate_origin_or_cosigner_name(vk.key_name.as_slice(), false)?;
                if vk.public_key.len() != ML_DSA_44_PUBLIC_KEY_LEN {
                    return Err(NoteError::InvalidPublicKeyLength);
                }
            },
        }
        let expected_id = compute_key_id(hasher, vk.key_name.as_slice(), vk.sig_type, vk.public_key.as_slice());
        if !key_id_eq(vk.key_id, expected_id) {
            return Err(NoteError::KeyIdMismatch);
        }
        i += 1;
    }

    let mut a: usize = 0;
    while a < required_vkeys.len()
        invariant
            a <= required_vkeys.len(),
            forall|k: int| 0 <= k < required_vkeys.len() ==> spec_vkey_wf(required_vkeys@[k]),
            forall|p: int, q: int|
                0 <= p < a && p < q < required_vkeys.len()
                    ==> !(required_vkeys@[p].key_name@ == required_vkeys@[q].key_name@
                        && required_vkeys@[p].key_id == required_vkeys@[q].key_id),
        decreases required_vkeys.len() - a,
    {
        let mut b: usize = a + 1;
        while b < required_vkeys.len()
            invariant
                a < required_vkeys.len(),
                a + 1 <= b <= required_vkeys.len(),
                forall|q: int|
                    a < q < b
                        ==> !(required_vkeys@[a as int].key_name@ == required_vkeys@[q].key_name@
                            && required_vkeys@[a as int].key_id == required_vkeys@[q].key_id),
            decreases required_vkeys.len() - b,
        {
            if bytes_eq(required_vkeys[a].key_name.as_slice(), required_vkeys[b].key_name.as_slice())
                && key_id_eq(required_vkeys[a].key_id, required_vkeys[b].key_id)
            {
                return Err(NoteError::DuplicatePolicyKey);
            }
            b += 1;
        }
        a += 1;
    }
    Ok(())
}

fn find_matching_sig(sigs: &[SignatureLine], vk: &VerifierKey) -> (out: Option<usize>)
    ensures
        match out {
            Some(idx) => idx < sigs@.len() && spec_line_matches_vkey(sigs@[idx as int], *vk),
            None => forall|s: int| 0 <= s < sigs@.len() ==> !spec_line_matches_vkey(sigs@[s], *vk),
        },
{
    let mut s: usize = 0;
    while s < sigs.len()
        invariant
            s <= sigs.len(),
            forall|j: int| 0 <= j < s ==> !spec_line_matches_vkey(sigs@[j], *vk),
        decreases sigs.len() - s,
    {
        if bytes_eq(sigs[s].key_name.as_slice(), vk.key_name.as_slice())
            && key_id_eq(sigs[s].key_id, vk.key_id)
        {
            return Some(s);
        }
        s += 1;
    }
    None
}

fn compute_min_cosig_ts(cp: &SignedCheckpoint, vkeys: &[VerifierKey]) -> (out: Option<u64>)
    requires
        spec_note_wf(*cp),
        forall|k: int| 0 <= k < vkeys@.len() ==> spec_vkey_satisfied(*cp, vkeys@[k]),
    ensures
        out == spec_min_cosig_ts(*cp, vkeys@),
{
    let mut idx: usize = vkeys.len();
    let mut acc: Option<u64> = None;
    while idx > 0
        invariant
            idx <= vkeys.len(),
            spec_note_wf(*cp),
            forall|k: int| 0 <= k < vkeys@.len() ==> spec_vkey_satisfied(*cp, vkeys@[k]),
            acc == spec_min_cosig_ts_aux(*cp, vkeys@, idx as nat),
        decreases idx,
    {
        idx -= 1;
        let vk = &vkeys[idx];
        match vk.sig_type {
            SignatureType::Ed25519 => {
                // `spec_min_cosig_ts_aux` passes `rest` through unchanged.
            },
            SignatureType::MlDsa44CheckpointCosig => {
                let s = match find_matching_sig(cp.signatures.as_slice(), vk) {
                    Some(i) => i,
                    None => {
                        proof {
                            assert(spec_vkey_satisfied(*cp, vkeys@[idx as int]));
                        }
                        // Unreachable because `spec_vkey_satisfied` guarantees a matching signature.
                        return acc;
                    },
                };
                proof {
                    assert(spec_vkey_satisfied(*cp, *vk));
                    let s_wit = choose|s0: int|
                        0 <= s0 < cp.signatures.len()
                            && spec_line_matches_vkey(cp.signatures[s0], *vk)
                            && spec_line_verifies_vkey(*cp, cp.signatures[s0], *vk);
                    // Uniqueness of `(key_name, key_id)` forces `s == s_wit`.
                    assert(s as int == s_wit);
                    assert(cp.signatures[s as int].payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN);
                    assert(exists|s0: int|
                        0 <= s0 < cp.signatures.len()
                            && spec_line_matches_vkey(cp.signatures[s0], *vk)
                            && cp.signatures[s0].payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN);
                    let s_ch = choose|s0: int|
                        0 <= s0 < cp.signatures.len()
                            && spec_line_matches_vkey(cp.signatures[s0], *vk)
                            && cp.signatures[s0].payload.len() == ML_DSA_44_COSIG_PAYLOAD_LEN;
                    assert(s_ch == s as int);
                }
                let ts = read_be_u64_prefix(cp.signatures[s].payload.as_slice());
                acc = match acc {
                    None => Some(ts),
                    Some(r) => Some(if ts < r { ts } else { r }),
                };
            },
        }
    }
    acc
}

// ---------------------------------------------------------------------------
// Locked `PolicyAndWitnessContract` Implementation
// ---------------------------------------------------------------------------

proof fn lemma_vkey_parts(raw: Seq<u8>, p1: int, vk: VerifierKey)
    requires
        spec_vkey_wf(vk),
        raw == spec_encode_vkey(vk),
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
    ensures
        p1 == vk.key_name@.len(),
        p1 + 10 <= raw.len(),
        raw[p1 + 9] == b'+',
        raw.subrange(0, p1) == vk.key_name@,
        raw.subrange(p1 + 1, p1 + 9) == spec_hex_key_id(vk.key_id),
        raw.subrange(p1 + 10, raw.len() as int)
            == spec_b64_encode(seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@),
{
    lemma_valid_key_name_no_delims(vk.key_name@);
    let e = spec_encode_vkey(vk);
    let n = vk.key_name@.len() as int;
    assert(e[n] == b'+');
    if p1 < n {
        assert(e[p1] == vk.key_name@[p1]);
    }
    if n < p1 {
        assert(raw[n] != b'+');
    }
    assert(p1 == n);
    assert(e.len() >= n + 10);
    assert(e[n + 9] == b'+');
    assert(raw.subrange(0, p1) =~= vk.key_name@);
    assert(raw.subrange(p1 + 1, p1 + 9) =~= spec_hex_key_id(vk.key_id));
    assert(raw.subrange(p1 + 10, raw.len() as int)
        =~= spec_b64_encode(seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@));
}

fn parse_vkey_type_and_pk(
    name_slice: &[u8],
    type_and_pk: &[u8],
) -> (out: Result<SignatureType, NoteError>)
    ensures
        match out {
            Ok(sig_type) => {
                type_and_pk@.len() >= 1
                    && type_and_pk@[0] == spec_sig_type_byte(sig_type)
                    && match sig_type {
                        SignatureType::Ed25519 => {
                            spec_valid_note_key_name(name_slice@)
                                && type_and_pk@.len() == 1 + ED25519_PUBLIC_KEY_LEN
                        },
                        SignatureType::MlDsa44CheckpointCosig => {
                            spec_valid_origin_or_cosigner_name(name_slice@)
                                && type_and_pk@.len() == 1 + ML_DSA_44_PUBLIC_KEY_LEN
                        },
                    }
            },
            Err(_) => {
                forall|vk: VerifierKey|
                    !(spec_vkey_wf(vk)
                        && name_slice@ == vk.key_name@
                        && type_and_pk@ == seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@)
            },
        },
{
    if type_and_pk.is_empty() {
        return Err(NoteError::UnsupportedSignatureType);
    }
    if type_and_pk[0] == SIG_TYPE_ED25519 {
        validate_note_key_name(name_slice)?;
        if type_and_pk.len() != 1 + ED25519_PUBLIC_KEY_LEN {
            return Err(NoteError::InvalidPublicKeyLength);
        }
        Ok(SignatureType::Ed25519)
    } else if type_and_pk[0] == SIG_TYPE_ML_DSA_44_CHECKPOINT_COSIG {
        validate_origin_or_cosigner_name(name_slice, false)?;
        if type_and_pk.len() != 1 + ML_DSA_44_PUBLIC_KEY_LEN {
            return Err(NoteError::InvalidPublicKeyLength);
        }
        Ok(SignatureType::MlDsa44CheckpointCosig)
    } else {
        Err(NoteError::UnsupportedSignatureType)
    }
}

proof fn lemma_vkey_bad_delim(raw: Seq<u8>, p1: int)
    requires
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
        p1 == 0 || raw.len() - p1 < 10 || raw[p1 + 9] != b'+',
    ensures
        forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw != spec_encode_vkey(vk),
{
    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw != spec_encode_vkey(vk) by {
        if raw == spec_encode_vkey(vk) {
            lemma_vkey_parts(raw, p1, vk);
            lemma_valid_key_name_no_delims(vk.key_name@);
        }
    }
}

proof fn lemma_vkey_bad_hex(raw: Seq<u8>, p1: int)
    requires
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
        p1 + 10 <= raw.len(),
        raw[p1 + 9] == b'+',
        forall|id: KeyId| raw.subrange(p1 + 1, p1 + 9) != spec_hex_key_id(id),
    ensures
        forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw != spec_encode_vkey(vk),
{
    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw != spec_encode_vkey(vk) by {
        if raw == spec_encode_vkey(vk) {
            lemma_vkey_parts(raw, p1, vk);
        }
    }
}

proof fn lemma_vkey_bad_b64(raw: Seq<u8>, p1: int)
    requires
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
        p1 + 10 <= raw.len(),
        raw[p1 + 9] == b'+',
        forall|b: Seq<u8>| raw.subrange(p1 + 10, raw.len() as int) != spec_b64_encode(b),
    ensures
        forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw != spec_encode_vkey(vk),
{
    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw != spec_encode_vkey(vk) by {
        if raw == spec_encode_vkey(vk) {
            lemma_vkey_parts(raw, p1, vk);
        }
    }
}

proof fn lemma_vkey_bad_type_pk(raw: Seq<u8>, p1: int, type_and_pk: Seq<u8>)
    requires
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
        p1 + 10 <= raw.len(),
        raw[p1 + 9] == b'+',
        raw.subrange(p1 + 10, raw.len() as int) == spec_b64_encode(type_and_pk),
        forall|vk: VerifierKey|
            !(spec_vkey_wf(vk)
                && raw.subrange(0, p1) == vk.key_name@
                && type_and_pk == seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@),
    ensures
        forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw != spec_encode_vkey(vk),
{
    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw != spec_encode_vkey(vk) by {
        if raw == spec_encode_vkey(vk) {
            lemma_vkey_parts(raw, p1, vk);
            lemma_b64_encode_props(type_and_pk);
            lemma_b64_encode_props(seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@);
        }
    }
}

proof fn lemma_vkey_bad_key_id(
    raw: Seq<u8>,
    p1: int,
    key_id: KeyId,
    sig_type: SignatureType,
    public_key: Seq<u8>,
)
    requires
        0 <= p1 < raw.len(),
        raw[p1] == b'+',
        forall|j: int| 0 <= j < p1 ==> raw[j] != b'+',
        p1 + 10 <= raw.len(),
        raw[p1 + 9] == b'+',
        raw.subrange(p1 + 1, p1 + 9) == spec_hex_key_id(key_id),
        raw.subrange(p1 + 10, raw.len() as int)
            == spec_b64_encode(seq![spec_sig_type_byte(sig_type)] + public_key),
        key_id != spec_key_id(raw.subrange(0, p1), sig_type, public_key),
    ensures
        forall|vk: VerifierKey| spec_vkey_wf(vk) ==> raw != spec_encode_vkey(vk),
{
    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw != spec_encode_vkey(vk) by {
        if raw == spec_encode_vkey(vk) {
            lemma_vkey_parts(raw, p1, vk);
            lemma_hex_key_id_injective(key_id, vk.key_id);
            let a = seq![spec_sig_type_byte(sig_type)] + public_key;
            let b = seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@;
            lemma_b64_encode_props(a);
            lemma_b64_encode_props(b);
            assert(a == b);
            assert(a[0] == b[0]);
            assert(sig_type == vk.sig_type);
            assert(public_key =~= vk.public_key@) by {
                assert forall|i: int| 0 <= i < public_key.len() implies public_key[i] == vk.public_key@[i] by {
                    assert(a[i + 1] == b[i + 1]);
                }
            }
        }
    }
}

impl PolicyAndWitnessContract for VerifiedTlogCore {
    fn parse_vkey<H: HashOracle>(hasher: &H, raw: &[u8]) -> (out: Result<VerifierKey, NoteError>) {
        let p1 = match find_byte(raw, 0, b'+') {
            Some(idx) => idx,
            None => {
                proof {
                    assert forall|vk: VerifierKey| spec_vkey_wf(vk) implies raw@ != spec_encode_vkey(vk) by {
                        let e = spec_encode_vkey(vk);
                        assert(e[vk.key_name@.len() as int] == b'+');
                    }
                }
                return Err(NoteError::InvalidKeyName);
            },
        };
        if p1 == 0 {
            proof {
                lemma_vkey_bad_delim(raw@, p1 as int);
            }
            return Err(NoteError::InvalidKeyName);
        }
        if raw.len() - p1 < 10 || raw[p1 + 9] != b'+' {
            proof {
                lemma_vkey_bad_delim(raw@, p1 as int);
            }
            return Err(NoteError::KeyIdMismatch);
        }

        let name_slice = &raw[0..p1];
        let hex_slice = &raw[p1 + 1..p1 + 9];
        let b64_slice = &raw[p1 + 10..];

        let key_id = match decode_hex_key_id(hex_slice) {
            Ok(id) => id,
            Err(e) => {
                proof {
                    lemma_vkey_bad_hex(raw@, p1 as int);
                }
                return Err(e);
            },
        };
        let type_and_pk = match b64_decode(b64_slice) {
            Ok(v) => v,
            Err(e) => {
                proof {
                    lemma_vkey_bad_b64(raw@, p1 as int);
                }
                return Err(e);
            },
        };
        let sig_type = match parse_vkey_type_and_pk(name_slice, type_and_pk.as_slice()) {
            Ok(t) => t,
            Err(e) => {
                proof {
                    lemma_vkey_bad_type_pk(raw@, p1 as int, type_and_pk@);
                }
                return Err(e);
            },
        };

        let key_name = slice_to_vec(name_slice);
        let public_key = slice_to_vec(&type_and_pk[1..]);
        let expected_id = compute_key_id(hasher, key_name.as_slice(), sig_type, public_key.as_slice());
        if !key_id_eq(key_id, expected_id) {
            proof {
                assert(seq![spec_sig_type_byte(sig_type)] + public_key@ =~= type_and_pk@);
                lemma_vkey_bad_key_id(raw@, p1 as int, key_id, sig_type, public_key@);
            }
            return Err(NoteError::KeyIdMismatch);
        }

        let vk = VerifierKey {
            key_name,
            key_id,
            sig_type,
            public_key,
        };
        proof {
            assert(seq![spec_sig_type_byte(vk.sig_type)] + vk.public_key@ =~= type_and_pk@);
            assert(raw@ =~= spec_encode_vkey(vk));
        }
        Ok(vk)
    }

    fn encode_checkpoint_cosig_message(
        cosigner_name: &[u8],
        timestamp: u64,
        log_origin: &[u8],
        tree_size: u64,
        root_hash: Hash32,
    ) -> (out: Result<Vec<u8>, NoteError>) {
        if timestamp == 0 {
            return Err(NoteError::ZeroCosigTimestamp);
        }
        validate_origin_or_cosigner_name(cosigner_name, false)?;
        validate_origin_or_cosigner_name(log_origin, true)?;

        let mut buf: Vec<u8> = Vec::with_capacity(
            12 + 1 + cosigner_name.len() + 8 + 1 + log_origin.len() + 8 + 8 + HASH_LEN,
        );
        push_slice(&mut buf, &COSIGNED_SUBTREE_LABEL);
        buf.push(cosigner_name.len() as u8);
        push_slice(&mut buf, cosigner_name);
        push_u64_be(&mut buf, timestamp);
        buf.push(log_origin.len() as u8);
        push_slice(&mut buf, log_origin);
        push_u64_be(&mut buf, 0u64);
        push_u64_be(&mut buf, tree_size);
        push_slice(&mut buf, &root_hash.0);
        proof {
            assert(buf@ =~= spec_cosigned_checkpoint_bytes(
                cosigner_name@,
                timestamp,
                log_origin@,
                tree_size,
                root_hash,
            ));
        }
        Ok(buf)
    }

    fn verify_checkpoint_note<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        verifier: &S,
        raw_note: &[u8],
        expected_origin: &[u8],
        required_vkeys: &[VerifierKey],
    ) -> (out: Result<VerifiedCheckpoint<H, S>, NoteError>) {
        if raw_note.len() > MAX_NOTE_BYTES {
            return Err(NoteError::NoteTooLarge);
        }
        validate_policy_vkeys(hasher, required_vkeys)?;
        let (cp, body_len) = parse_signed_checkpoint(raw_note)?;

        if !bytes_eq(cp.body.origin.as_slice(), expected_origin) {
            proof {
                assert forall|cp2: SignedCheckpoint|
                    !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                        && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                    if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                        lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                    }
                }
            }
            return Err(NoteError::OriginMismatch);
        }

        if !cp.body.extension_lines.is_empty() {
            let mut has_ed25519 = false;
            let mut k: usize = 0;
            while k < required_vkeys.len()
                invariant
                    k <= required_vkeys.len(),
                    has_ed25519 <==> exists|j: int|
                        0 <= j < k && required_vkeys@[j].sig_type == SignatureType::Ed25519,
                decreases required_vkeys.len() - k,
            {
                if matches!(required_vkeys[k].sig_type, SignatureType::Ed25519) {
                    has_ed25519 = true;
                }
                k += 1;
            }
            if !has_ed25519 {
                proof {
                    assert forall|cp2: SignedCheckpoint|
                        !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                            && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                        if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                            lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                        }
                    }
                }
                return Err(NoteError::UnauthenticatedExtensionLines);
            }
        }

        let body_bytes = &raw_note[0..body_len];
        let mut k: usize = 0;
        while k < required_vkeys.len()
            invariant
                k <= required_vkeys.len(),
                raw_note@ == spec_note_bytes(cp),
                spec_note_wf(cp),
                spec_policy_vkeys_wf(required_vkeys@),
                cp.body.origin@ == expected_origin@,
                body_bytes@ == spec_checkpoint_text(cp.body),
                forall|cp2: SignedCheckpoint|
                    (raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)) ==> spec_cp_eq(cp, cp2),
                forall|j: int| 0 <= j < k ==> spec_vkey_satisfied(cp, required_vkeys@[j]),
            decreases required_vkeys.len() - k,
        {
            let vk = &required_vkeys[k];
            let s = match find_matching_sig(cp.signatures.as_slice(), vk) {
                Some(idx) => idx,
                None => {
                    proof {
                        assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                        assert forall|cp2: SignedCheckpoint|
                            !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                            if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                            }
                        }
                    }
                    return Err(NoteError::RequiredKeyMissing);
                },
            };
            let sig = &cp.signatures[s];
            match vk.sig_type {
                SignatureType::Ed25519 => {
                    if sig.payload.len() != ED25519_SIGNATURE_LEN {
                        proof {
                            assert(!spec_line_verifies_vkey(cp, cp.signatures[s as int], *vk));
                            assert forall|s2: int|
                                0 <= s2 < cp.signatures.len() && spec_line_matches_vkey(cp.signatures[s2], *vk)
                                implies s2 == s as int by {}
                            assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                            assert forall|cp2: SignedCheckpoint|
                                !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                    && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                                if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                    lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                                }
                            }
                        }
                        return Err(NoteError::InvalidSignatureLength);
                    }
                    if !verifier.verify_signature(
                        SignatureType::Ed25519,
                        vk.public_key.as_slice(),
                        body_bytes,
                        sig.payload.as_slice(),
                    ) {
                        proof {
                            assert(!spec_line_verifies_vkey(cp, cp.signatures[s as int], *vk));
                            assert forall|s2: int|
                                0 <= s2 < cp.signatures.len() && spec_line_matches_vkey(cp.signatures[s2], *vk)
                                implies s2 == s as int by {}
                            assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                            assert forall|cp2: SignedCheckpoint|
                                !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                    && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                                if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                    lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                                }
                            }
                        }
                        return Err(NoteError::KnownKeySignatureInvalid);
                    }
                },
                SignatureType::MlDsa44CheckpointCosig => {
                    if sig.payload.len() != ML_DSA_44_COSIG_PAYLOAD_LEN {
                        proof {
                            assert(!spec_line_verifies_vkey(cp, cp.signatures[s as int], *vk));
                            assert forall|s2: int|
                                0 <= s2 < cp.signatures.len() && spec_line_matches_vkey(cp.signatures[s2], *vk)
                                implies s2 == s as int by {}
                            assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                            assert forall|cp2: SignedCheckpoint|
                                !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                    && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                                if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                    lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                                }
                            }
                        }
                        return Err(NoteError::InvalidSignatureLength);
                    }
                    let ts = read_be_u64_prefix(sig.payload.as_slice());
                    if ts == 0 {
                        proof {
                            assert(!spec_line_verifies_vkey(cp, cp.signatures[s as int], *vk));
                            assert forall|s2: int|
                                0 <= s2 < cp.signatures.len() && spec_line_matches_vkey(cp.signatures[s2], *vk)
                                implies s2 == s as int by {}
                            assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                            assert forall|cp2: SignedCheckpoint|
                                !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                    && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                                if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                    lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                                }
                            }
                        }
                        return Err(NoteError::ZeroCosigTimestamp);
                    }
                    let cosig_msg = match Self::encode_checkpoint_cosig_message(
                        vk.key_name.as_slice(),
                        ts,
                        cp.body.origin.as_slice(),
                        cp.body.tree_size,
                        cp.body.root_hash,
                    ) {
                        Ok(m) => m,
                        Err(e) => {
                            // Unreachable: `ts > 0` and both names are validated.
                            assert(spec_vkey_wf(required_vkeys@[k as int]));
                            return Err(e);
                        },
                    };
                    let raw_sig = &sig.payload[ML_DSA_44_TIMESTAMP_LEN..ML_DSA_44_COSIG_PAYLOAD_LEN];
                    if !verifier.verify_signature(
                        SignatureType::MlDsa44CheckpointCosig,
                        vk.public_key.as_slice(),
                        cosig_msg.as_slice(),
                        raw_sig,
                    ) {
                        proof {
                            assert(!spec_line_verifies_vkey(cp, cp.signatures[s as int], *vk));
                            assert forall|s2: int|
                                0 <= s2 < cp.signatures.len() && spec_line_matches_vkey(cp.signatures[s2], *vk)
                                implies s2 == s as int by {}
                            assert(!spec_vkey_satisfied(cp, required_vkeys@[k as int]));
                            assert forall|cp2: SignedCheckpoint|
                                !(raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2)
                                    && spec_policy_accepts(cp2, expected_origin@, required_vkeys@)) by {
                                if raw_note@ == spec_note_bytes(cp2) && spec_note_wf(cp2) {
                                    lemma_cp_eq_policy_accepts(cp, cp2, expected_origin@, required_vkeys@);
                                }
                            }
                        }
                        return Err(NoteError::KnownKeySignatureInvalid);
                    }
                },
            }
            proof {
                assert(spec_line_matches_vkey(cp.signatures[s as int], required_vkeys@[k as int]));
                assert(spec_line_verifies_vkey(cp, cp.signatures[s as int], required_vkeys@[k as int]));
                assert(spec_vkey_satisfied(cp, required_vkeys@[k as int]));
            }
            k += 1;
        }

        let min_ts = compute_min_cosig_ts(&cp, required_vkeys);
        let origin_out = slice_to_vec(cp.body.origin.as_slice());
        let verified_vkeys_out = clone_vkeys(required_vkeys);
        let vc = VerifiedCheckpoint::new_verified(
            origin_out,
            verified_vkeys_out,
            cp.body.tree_size,
            cp.body.root_hash,
            min_ts,
        );
        proof {
            assert(raw_note@ == spec_note_bytes(cp)
                && spec_note_wf(cp)
                && spec_policy_accepts(cp, expected_origin@, required_vkeys@)
                && vc.spec_origin() == cp.body.origin@
                && spec_vkeys_eq(vc.spec_verified_vkeys(), required_vkeys@)
                && vc.spec_tree_size() == cp.body.tree_size
                && vc.spec_root_hash() == cp.body.root_hash
                && vc.spec_min_cosig_timestamp() == spec_min_cosig_ts(cp, required_vkeys@));
        }
        Ok(vc)
    }

    fn witness_init<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        _verifier: &S,
        origin: &[u8],
        required_vkeys: &[VerifierKey],
    ) -> (state: WitnessState<H, S>) {
        let empty: [u8; 0] = [];
        let empty_root = hasher.sha256(&empty);
        proof {
            assert(empty@ =~= Seq::<u8>::empty());
        }
        WitnessState::new_state(
            slice_to_vec(origin),
            clone_vkeys(required_vkeys),
            0,
            empty_root,
        )
    }

    fn witness_advance<H: HashOracle, S: SignatureOracle>(
        hasher: &H,
        state: &mut WitnessState<H, S>,
        candidate: &VerifiedCheckpoint<H, S>,
        consistency_proof: &[Hash32],
    ) -> (out: Result<(), WitnessError>) {
        if !bytes_eq(candidate.origin(), state.origin()) {
            return Err(WitnessError::OriginMismatch);
        }
        if !vkeys_eq(candidate.verified_vkeys(), state.required_vkeys()) {
            return Err(WitnessError::PolicyMismatch);
        }
        if candidate.tree_size() < state.last_tree_size() {
            return Err(WitnessError::StaleTreeSize);
        }
        if candidate.tree_size() == state.last_tree_size()
            && !hash32_eq(candidate.root_hash(), state.last_root_hash())
        {
            return Err(WitnessError::RootMismatchAtEqualSize);
        }
        if state.last_tree_size() == 0 {
            if !consistency_proof.is_empty() {
                return Err(WitnessError::InvalidConsistencyProof);
            }
            state.set_tip(candidate.tree_size(), candidate.root_hash());
            return Ok(());
        }
        match Self::verify_consistency(
            hasher,
            state.last_tree_size(),
            candidate.tree_size(),
            state.last_root_hash(),
            candidate.root_hash(),
            consistency_proof,
        ) {
            Ok(()) => {
                state.set_tip(candidate.tree_size(), candidate.root_hash());
                Ok(())
            },
            Err(_) => Err(WitnessError::InvalidConsistencyProof),
        }
    }
}

fn clone_vkey(vk: &VerifierKey) -> (out: VerifierKey)
    ensures
        spec_vkey_eq(out, *vk),
{
    let key_name = slice_to_vec(vk.key_name.as_slice());
    let public_key = slice_to_vec(vk.public_key.as_slice());
    VerifierKey {
        key_name,
        key_id: vk.key_id,
        sig_type: vk.sig_type,
        public_key,
    }
}

fn clone_vkeys(vkeys: &[VerifierKey]) -> (out: Vec<VerifierKey>)
    ensures
        spec_vkeys_eq(out@, vkeys@),
{
    let mut out: Vec<VerifierKey> = Vec::with_capacity(vkeys.len());
    let mut i: usize = 0;
    while i < vkeys.len()
        invariant
            0 <= i <= vkeys.len(),
            out@.len() == i,
            forall|j: int| 0 <= j < i ==> spec_vkey_eq(out@[j], vkeys@[j]),
        decreases vkeys.len() - i,
    {
        out.push(clone_vkey(&vkeys[i]));
        i += 1;
    }
    out
}

#[allow(clippy::match_like_matches_macro)]
fn sig_type_eq(a: SignatureType, b: SignatureType) -> (out: bool)
    ensures
        out == (a == b),
{
    match (a, b) {
        (SignatureType::Ed25519, SignatureType::Ed25519) => true,
        (SignatureType::MlDsa44CheckpointCosig, SignatureType::MlDsa44CheckpointCosig) => true,
        _ => false,
    }
}

fn vkey_eq(a: &VerifierKey, b: &VerifierKey) -> (out: bool)
    ensures
        out == spec_vkey_eq(*a, *b),
{
    let name_same = bytes_eq(a.key_name.as_slice(), b.key_name.as_slice());
    let id_same = key_id_eq(a.key_id, b.key_id);
    let type_same = sig_type_eq(a.sig_type, b.sig_type);
    let pk_same = bytes_eq(a.public_key.as_slice(), b.public_key.as_slice());
    name_same && id_same && type_same && pk_same
}

fn vkeys_eq(a: &[VerifierKey], b: &[VerifierKey]) -> (out: bool)
    ensures
        out == spec_vkeys_eq(a@, b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            a.len() == b.len(),
            0 <= i <= a.len(),
            forall|j: int| 0 <= j < i ==> spec_vkey_eq(a@[j], b@[j]),
        decreases a.len() - i,
    {
        if !vkey_eq(&a[i], &b[i]) {
            proof {
                assert(!spec_vkey_eq(a@[i as int], b@[i as int]));
            }
            return false;
        }
        i += 1;
    }
    true
}

} // verus!
