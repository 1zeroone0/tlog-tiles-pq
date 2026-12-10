//! C2SP tile coordinate addressing and entry bundle codecs (`TileAndBundleContract`).
//!
//! Proof architecture:
//! - Encoders append exactly the bytes of the locked spec encoders.
//! - Decoders refine *total spec-level decoders* (`spec_decode_tile_path`, `spec_decode_bundle`).
//!   Round-trip lemmas (`decode(encode(x)) == Some(x)`) discharge every `Err` obligation:
//!   whenever the spec decoder fails, no valid value can encode to the input bytes.
//! - The tile path decoder parses loosely and then accepts only if the canonical re-encoding is
//!   byte-identical, so the `Ok` direction holds by construction.

use crate::contract::*;
use crate::spec::*;
use crate::VerifiedTlogCore;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Tile geometry (`256^level` lookup)
// ---------------------------------------------------------------------------

proof fn lemma_pow256_values()
    ensures
        spec_pow256(0) == 1,
        spec_pow256(1) == 0x100,
        spec_pow256(2) == 0x1_0000,
        spec_pow256(3) == 0x100_0000,
        spec_pow256(4) == 0x1_0000_0000,
        spec_pow256(5) == 0x100_0000_0000,
        spec_pow256(6) == 0x1_0000_0000_0000,
        spec_pow256(7) == 0x100_0000_0000_0000,
{
    reveal_with_fuel(spec_pow256, 9);
}

/// `256^level` for every level whose tiles can exist under a `u64` tree size.
fn pow256_u64(level: u8) -> (p: u64)
    requires
        level <= MAX_TILE_LEVEL_U64,
    ensures
        p as nat == spec_pow256(level as nat),
        p >= 1,
{
    proof {
        lemma_pow256_values();
    }
    match level {
        0 => 1,
        1 => 0x100,
        2 => 0x1_0000,
        3 => 0x100_0000,
        4 => 0x1_0000_0000,
        5 => 0x100_0000_0000,
        6 => 0x1_0000_0000_0000,
        _ => 0x100_0000_0000_0000,
    }
}

// ---------------------------------------------------------------------------
// Decimal helpers
// ---------------------------------------------------------------------------

/// Explicit form of `spec_dec_nat` for values below 1000 (at most three digits).
proof fn lemma_dec_nat_small(n: nat)
    requires
        n < 1000,
    ensures
        n < 10 ==> spec_dec_nat(n) == seq![(b'0' as nat + n) as u8],
        10 <= n < 100 ==> spec_dec_nat(n) == seq![
            (b'0' as nat + n / 10) as u8,
            (b'0' as nat + n % 10) as u8,
        ],
        100 <= n ==> spec_dec_nat(n) == seq![
            (b'0' as nat + n / 100) as u8,
            (b'0' as nat + (n / 10) % 10) as u8,
            (b'0' as nat + n % 10) as u8,
        ],
{
    reveal_with_fuel(spec_dec_nat, 3);
    if n < 10 {
    } else if n < 100 {
        assert(spec_dec_nat(n) =~= seq![(b'0' as nat + n / 10) as u8, (b'0' as nat + n % 10) as u8]);
    } else {
        assert((n / 10) / 10 == n / 100);
        assert(spec_dec_nat(n) =~= seq![
            (b'0' as nat + n / 100) as u8,
            (b'0' as nat + (n / 10) % 10) as u8,
            (b'0' as nat + n % 10) as u8,
        ]);
    }
}

fn push_dec_u8(out: &mut Vec<u8>, v: u8)
    ensures
        final(out)@ == old(out)@ + spec_dec_nat(v as nat),
{
    proof {
        lemma_dec_nat_small(v as nat);
    }
    if v >= 100 {
        out.push(b'0' + v / 100);
    }
    if v >= 10 {
        out.push(b'0' + (v / 10) % 10);
    }
    out.push(b'0' + v % 10);
    proof {
        assert(out@ =~= old(out)@ + spec_dec_nat(v as nat));
    }
}

fn push_dec3(out: &mut Vec<u8>, g: u64)
    requires
        g < 1000,
    ensures
        final(out)@ == old(out)@ + spec_dec3(g as nat),
{
    out.push(b'0' + ((g / 100) % 10) as u8);
    out.push(b'0' + ((g / 10) % 10) as u8);
    out.push(b'0' + (g % 10) as u8);
    proof {
        assert(out@ =~= old(out)@ + spec_dec3(g as nat));
    }
}

fn push_index_prefix(out: &mut Vec<u8>, m: u64)
    ensures
        final(out)@ == old(out)@ + spec_encode_tile_index_prefix(m as nat),
    decreases m,
{
    if m != 0 {
        push_index_prefix(out, m / 1000);
        out.push(b'x');
        push_dec3(out, m % 1000);
        out.push(b'/');
        proof {
            assert(out@ =~= old(out)@ + spec_encode_tile_index_prefix(m as nat));
        }
    } else {
        proof {
            assert(out@ =~= old(out)@ + spec_encode_tile_index_prefix(m as nat));
        }
    }
}

fn push_tile_prefix(out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + seq![b't', b'i', b'l', b'e', b'/'],
{
    out.push(b't');
    out.push(b'i');
    out.push(b'l');
    out.push(b'e');
    out.push(b'/');
    proof {
        assert(out@ =~= old(out)@ + seq![b't', b'i', b'l', b'e', b'/']);
    }
}

fn push_entries_marker(out: &mut Vec<u8>)
    ensures
        final(out)@ == old(out)@ + seq![b'e', b'n', b't', b'r', b'i', b'e', b's', b'/'],
{
    out.push(b'e');
    out.push(b'n');
    out.push(b't');
    out.push(b'r');
    out.push(b'i');
    out.push(b'e');
    out.push(b's');
    out.push(b'/');
    proof {
        assert(out@ =~= old(out)@ + seq![b'e', b'n', b't', b'r', b'i', b'e', b's', b'/']);
    }
}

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

// ---------------------------------------------------------------------------
// Spec-level (loose) tile path decoder
// ---------------------------------------------------------------------------

/// Value of an ASCII decimal digit (`0` for any other byte).
spec fn spec_digit_val(b: u8) -> nat {
    if b'0' <= b && b <= b'9' {
        (b - b'0') as nat
    } else {
        0
    }
}

spec fn spec_dec3_val(s: Seq<u8>, pos: int) -> nat {
    spec_digit_val(s[pos]) * 100 + spec_digit_val(s[pos + 1]) * 10 + spec_digit_val(s[pos + 2])
}

/// Consumes `x<DDD>/` groups starting at `pos`; returns `(end position, accumulated value)`.
spec fn spec_parse_groups(s: Seq<u8>, pos: int, acc: nat) -> (int, nat)
    decreases s.len() - pos,
{
    if 0 <= pos && pos + 5 <= s.len() && s[pos] == b'x' {
        spec_parse_groups(s, pos + 5, acc * 1000 + spec_dec3_val(s, pos + 1))
    } else {
        (pos, acc)
    }
}

spec fn spec_has_tile_prefix(s: Seq<u8>) -> bool {
    s.len() >= 5 && s[0] == b't' && s[1] == b'i' && s[2] == b'l' && s[3] == b'e' && s[4] == b'/'
}

spec fn spec_has_entries_marker(s: Seq<u8>) -> bool {
    s.len() >= 13 && s[5] == b'e' && s[6] == b'n' && s[7] == b't' && s[8] == b'r' && s[9] == b'i'
        && s[10] == b'e' && s[11] == b's' && s[12] == b'/'
}

/// Header decode: `(level or None for entry bundles, offset of the index)`.
spec fn spec_decode_header(s: Seq<u8>) -> Option<(Option<u8>, int)> {
    if !spec_has_tile_prefix(s) {
        None
    } else if spec_has_entries_marker(s) {
        Some((None, 13))
    } else if s.len() >= 7 && s[6] == b'/' {
        Some((Some(spec_digit_val(s[5]) as u8), 7))
    } else if s.len() >= 8 && s[7] == b'/' {
        Some((Some((spec_digit_val(s[5]) * 10 + spec_digit_val(s[6])) as u8), 8))
    } else {
        None
    }
}

/// Partial-width suffix decode for the bytes from `q` to the end (`.p/` is not inspected here).
spec fn spec_decode_width(s: Seq<u8>, q: int) -> Option<Option<u8>> {
    let rem = s.len() - q;
    if rem == 0 {
        Some(None)
    } else if rem == 4 || rem == 5 || rem == 6 {
        let w = if rem == 4 {
            spec_digit_val(s[q + 3])
        } else if rem == 5 {
            spec_digit_val(s[q + 3]) * 10 + spec_digit_val(s[q + 4])
        } else {
            spec_digit_val(s[q + 3]) * 100 + spec_digit_val(s[q + 4]) * 10 + spec_digit_val(s[q + 5])
        };
        if w <= 255 {
            Some(Some(w as u8))
        } else {
            None
        }
    } else {
        None
    }
}

spec fn spec_decode_tile_path(s: Seq<u8>) -> Option<TilePath> {
    match spec_decode_header(s) {
        None => None,
        Some((level, start)) => {
            let (pos, acc) = spec_parse_groups(s, start, 0);
            if pos + 3 > s.len() {
                None
            } else {
                let n = acc * 1000 + spec_dec3_val(s, pos);
                if n > u64::MAX {
                    None
                } else {
                    match spec_decode_width(s, pos + 3) {
                        None => None,
                        Some(partial_width) => Some(
                            match level {
                                Some(l) => TilePath::HashTile { level: l, index: n as u64, partial_width },
                                None => TilePath::EntryBundle { index: n as u64, partial_width },
                            },
                        ),
                    }
                }
            }
        },
    }
}

spec fn spec_tile_header(p: TilePath) -> Seq<u8> {
    match p {
        TilePath::HashTile { level, .. } => {
            seq![b't', b'i', b'l', b'e', b'/'] + spec_dec_nat(level as nat) + seq![b'/']
        },
        TilePath::EntryBundle { .. } => {
            seq![b't', b'i', b'l', b'e', b'/', b'e', b'n', b't', b'r', b'i', b'e', b's', b'/']
        },
    }
}

spec fn spec_tile_level(p: TilePath) -> Option<u8> {
    match p {
        TilePath::HashTile { level, .. } => Some(level),
        TilePath::EntryBundle { .. } => None,
    }
}

spec fn spec_tile_index(p: TilePath) -> u64 {
    match p {
        TilePath::HashTile { index, .. } => index,
        TilePath::EntryBundle { index, .. } => index,
    }
}

spec fn spec_tile_partial(p: TilePath) -> Option<u8> {
    match p {
        TilePath::HashTile { partial_width, .. } => partial_width,
        TilePath::EntryBundle { partial_width, .. } => partial_width,
    }
}

proof fn lemma_parse_groups_mono(s: Seq<u8>, pos: int, acc: nat)
    ensures
        spec_parse_groups(s, pos, acc).1 >= acc,
    decreases s.len() - pos,
{
    if 0 <= pos && pos + 5 <= s.len() && s[pos] == b'x' {
        lemma_parse_groups_mono(s, pos + 5, acc * 1000 + spec_dec3_val(s, pos + 1));
    }
}

proof fn lemma_dec3_val(s: Seq<u8>, pos: int, g: nat)
    requires
        g < 1000,
        0 <= pos,
        pos + 3 <= s.len(),
        s.subrange(pos, pos + 3) == spec_dec3(g),
    ensures
        spec_dec3_val(s, pos) == g,
        b'0' <= s[pos] <= b'9',
{
    let d = spec_dec3(g);
    assert(s[pos] == s.subrange(pos, pos + 3)[0]);
    assert(s[pos + 1] == s.subrange(pos, pos + 3)[1]);
    assert(s[pos + 2] == s.subrange(pos, pos + 3)[2]);
    assert(d[0] == (b'0' as nat + ((g / 100) % 10)) as u8);
    assert(d[1] == (b'0' as nat + ((g / 10) % 10)) as u8);
    assert(d[2] == (b'0' as nat + (g % 10)) as u8);
    assert(spec_digit_val(s[pos]) == (g / 100) % 10);
    assert(spec_digit_val(s[pos + 1]) == (g / 10) % 10);
    assert(spec_digit_val(s[pos + 2]) == g % 10);
}

/// Parsing over an embedded `spec_encode_tile_index_prefix(m)` accumulates exactly `m`.
proof fn lemma_parse_groups_prefix(s: Seq<u8>, a: int, m: nat)
    requires
        0 <= a,
        a + spec_encode_tile_index_prefix(m).len() <= s.len(),
        s.subrange(a, a + spec_encode_tile_index_prefix(m).len()) == spec_encode_tile_index_prefix(m),
    ensures
        spec_parse_groups(s, a, 0) == spec_parse_groups(s, a + spec_encode_tile_index_prefix(m).len(), m),
    decreases m,
{
    let p = spec_encode_tile_index_prefix(m);
    if m != 0 {
        let m1 = (m / 1000) as nat;
        let g = m % 1000;
        let p1 = spec_encode_tile_index_prefix(m1);
        let b = a + p1.len();
        assert(p == p1 + seq![b'x'] + spec_dec3(g) + seq![b'/']);
        assert(p.len() == p1.len() + 5);
        let w = s.subrange(a, a + p.len());
        assert(s.subrange(a, b) =~= p1) by {
            assert forall|i: int| 0 <= i < p1.len() implies s.subrange(a, b)[i] == #[trigger] p1[i] by {
                assert(s[a + i] == w[i]);
                assert(p[i] == p1[i]);
            }
        }
        lemma_parse_groups_prefix(s, a, m1);
        assert(s[b] == w[p1.len() as int]);
        assert(p[p1.len() as int] == b'x');
        assert(s.subrange(b + 1, b + 4) =~= spec_dec3(g)) by {
            assert forall|i: int| 0 <= i < 3 implies s.subrange(b + 1, b + 4)[i] == spec_dec3(g)[i] by {
                assert(s[b + 1 + i] == w[p1.len() + 1 + i]);
                assert(p[p1.len() + 1 + i] == spec_dec3(g)[i]);
            }
        }
        lemma_dec3_val(s, b + 1, g);
        assert(m1 * 1000 + g == m);
        assert(spec_parse_groups(s, b, m1) == spec_parse_groups(s, b + 5, m1 * 1000 + spec_dec3_val(s, b + 1)));
    }
}

proof fn lemma_decode_header(p: TilePath, rest: Seq<u8>)
    requires
        spec_tile_path_valid(p),
    ensures
        spec_decode_header(spec_tile_header(p) + rest) == Some(
            (spec_tile_level(p), spec_tile_header(p).len() as int),
        ),
{
    let hdr = spec_tile_header(p);
    let s = hdr + rest;
    match p {
        TilePath::HashTile { level, .. } => {
            let l = level as nat;
            lemma_dec_nat_small(l);
            if l < 10 {
                assert(hdr =~= seq![b't', b'i', b'l', b'e', b'/', (b'0' as nat + l) as u8, b'/']);
                assert(hdr.len() == 7);
                assert(forall|i: int| 0 <= i < 7 ==> s[i] == hdr[i]);
                assert(s[5] == (b'0' as nat + l) as u8);
                assert(s[6] == b'/');
                assert(spec_digit_val(s[5]) == l);
            } else {
                assert(hdr =~= seq![
                    b't',
                    b'i',
                    b'l',
                    b'e',
                    b'/',
                    (b'0' as nat + l / 10) as u8,
                    (b'0' as nat + l % 10) as u8,
                    b'/',
                ]);
                assert(hdr.len() == 8);
                assert(forall|i: int| 0 <= i < 8 ==> s[i] == hdr[i]);
                assert(s[5] == (b'0' as nat + l / 10) as u8);
                assert(s[6] == (b'0' as nat + l % 10) as u8);
                assert(s[7] == b'/');
                assert(spec_digit_val(s[5]) * 10 + spec_digit_val(s[6]) == l);
            }
        },
        TilePath::EntryBundle { .. } => {
            assert(hdr.len() == 13);
            assert(forall|i: int| 0 <= i < 13 ==> s[i] == hdr[i]);
        },
    }
}

proof fn lemma_decode_width(s: Seq<u8>, q: int, pw: Option<u8>)
    requires
        0 <= q <= s.len(),
        s.skip(q) == spec_encode_partial_suffix(pw),
        match pw {
            Some(w) => 1 <= w,
            None => true,
        },
    ensures
        spec_decode_width(s, q) == Some(pw),
{
    let suf = spec_encode_partial_suffix(pw);
    assert(s.len() - q == suf.len());
    match pw {
        None => {},
        Some(w) => {
            let n = w as nat;
            lemma_dec_nat_small(n);
            let d = spec_dec_nat(n);
            assert(suf == seq![b'.', b'p', b'/'] + d);
            assert forall|i: int| 0 <= i < d.len() implies s[q + 3 + i] == d[i] by {
                assert(s[q + 3 + i] == s.skip(q)[3 + i]);
                assert(suf[3 + i] == d[i]);
            }
            if n < 10 {
                assert(s[q + 3] == d[0]);
            } else if n < 100 {
                assert(s[q + 3] == d[0]);
                assert(s[q + 4] == d[1]);
            } else {
                assert(s[q + 3] == d[0]);
                assert(s[q + 4] == d[1]);
                assert(s[q + 5] == d[2]);
            }
        },
    }
}

spec fn spec_tile_path_of(level: Option<u8>, index: u64, partial_width: Option<u8>) -> TilePath {
    match level {
        Some(l) => TilePath::HashTile { level: l, index, partial_width },
        None => TilePath::EntryBundle { index, partial_width },
    }
}

/// The canonical encoding is `header + index prefix + final group + partial suffix`.
proof fn lemma_tile_path_shape(p: TilePath)
    ensures
        spec_encode_tile_path(p) == spec_tile_header(p) + (spec_encode_tile_index_prefix(
            (spec_tile_index(p) as nat) / 1000,
        ) + spec_dec3((spec_tile_index(p) as nat) % 1000) + spec_encode_partial_suffix(spec_tile_partial(p))),
        p == spec_tile_path_of(spec_tile_level(p), spec_tile_index(p), spec_tile_partial(p)),
{
    let n = spec_tile_index(p) as nat;
    let rest = spec_encode_tile_index_prefix(n / 1000) + spec_dec3(n % 1000) + spec_encode_partial_suffix(
        spec_tile_partial(p),
    );
    assert(spec_encode_tile_path(p) =~= spec_tile_header(p) + rest);
}

/// Decoding succeeds on any byte string whose parts sit at the expected offsets.
proof fn lemma_decode_from_parts(s: Seq<u8>, level: Option<u8>, a: int, index: u64, pw: Option<u8>)
    requires
        0 <= a,
        spec_decode_header(s) == Some((level, a)),
        a + spec_encode_tile_index_prefix((index as nat) / 1000).len() + 3 <= s.len(),
        s.subrange(a, a + spec_encode_tile_index_prefix((index as nat) / 1000).len())
            == spec_encode_tile_index_prefix((index as nat) / 1000),
        s.subrange(
            a + spec_encode_tile_index_prefix((index as nat) / 1000).len(),
            a + spec_encode_tile_index_prefix((index as nat) / 1000).len() + 3,
        ) == spec_dec3((index as nat) % 1000),
        s.skip(a + spec_encode_tile_index_prefix((index as nat) / 1000).len() + 3) == spec_encode_partial_suffix(
            pw,
        ),
        match pw {
            Some(w) => 1 <= w,
            None => true,
        },
    ensures
        spec_decode_tile_path(s) == Some(spec_tile_path_of(level, index, pw)),
{
    let n = index as nat;
    let m = n / 1000;
    let g = n % 1000;
    let b = a + spec_encode_tile_index_prefix(m).len();
    lemma_parse_groups_prefix(s, a, m);
    lemma_dec3_val(s, b, g);
    assert(s[b] != b'x');
    assert(spec_parse_groups(s, b, m) == (b, m));
    assert(spec_parse_groups(s, a, 0) == (b, m));
    assert(m * 1000 + g == n);
    assert(spec_dec3_val(s, b) == g);
    lemma_decode_width(s, b + 3, pw);
}

/// Completeness of the loose spec decoder on the image of the canonical encoder.
proof fn lemma_tile_path_roundtrip(p: TilePath)
    requires
        spec_tile_path_valid(p),
    ensures
        spec_decode_tile_path(spec_encode_tile_path(p)) == Some(p),
{
    let s = spec_encode_tile_path(p);
    let hdr = spec_tile_header(p);
    let n = spec_tile_index(p) as nat;
    let pw = spec_tile_partial(p);
    let pre = spec_encode_tile_index_prefix(n / 1000);
    let d3 = spec_dec3(n % 1000);
    let suf = spec_encode_partial_suffix(pw);
    let rest = pre + d3 + suf;
    lemma_tile_path_shape(p);
    lemma_decode_header(p, rest);
    let a = hdr.len() as int;
    let b = a + pre.len();
    assert(d3.len() == 3);
    assert(s.subrange(a, b) =~= pre);
    assert(s.subrange(b, b + 3) =~= d3);
    assert(s.skip(b + 3) =~= suf);
    lemma_decode_from_parts(s, spec_tile_level(p), a, spec_tile_index(p), pw);
}

// ---------------------------------------------------------------------------
// Exec loose tile path parser (refines `spec_decode_tile_path`)
// ---------------------------------------------------------------------------

fn digit_val(b: u8) -> (d: u8)
    ensures
        d as nat == spec_digit_val(b),
        d <= 9,
{
    if b.wrapping_sub(b'0') <= 9 {
        b - b'0'
    } else {
        0
    }
}

fn is_digit(b: u8) -> bool {
    b.wrapping_sub(b'0') <= 9
}

fn dec3_val(bytes: &[u8], pos: usize) -> (g: u64)
    requires
        pos + 3 <= bytes@.len(),
    ensures
        g as nat == spec_dec3_val(bytes@, pos as int),
        g <= 999,
{
    (digit_val(bytes[pos]) as u64) * 100 + (digit_val(bytes[pos + 1]) as u64) * 10 + (digit_val(
        bytes[pos + 2],
    ) as u64)
}

fn all_digits3(bytes: &[u8], pos: usize) -> bool
    requires
        pos + 3 <= bytes@.len(),
{
    is_digit(bytes[pos]) && is_digit(bytes[pos + 1]) && is_digit(bytes[pos + 2])
}

fn has_tile_prefix(bytes: &[u8]) -> (r: bool)
    ensures
        r == spec_has_tile_prefix(bytes@),
{
    bytes.len() >= 5 && bytes[0] == b't' && bytes[1] == b'i' && bytes[2] == b'l' && bytes[3] == b'e'
        && bytes[4] == b'/'
}

fn has_entries_marker(bytes: &[u8]) -> (r: bool)
    ensures
        r == spec_has_entries_marker(bytes@),
{
    bytes.len() >= 13 && bytes[5] == b'e' && bytes[6] == b'n' && bytes[7] == b't' && bytes[8] == b'r'
        && bytes[9] == b'i' && bytes[10] == b'e' && bytes[11] == b's' && bytes[12] == b'/'
}

/// Diagnostic only: classifies a level token that is not one or two bytes long.
fn classify_level_token(bytes: &[u8]) -> TilePathError
    requires
        bytes@.len() >= 5,
{
    let len = bytes.len();
    let mut i: usize = 5;
    while i < len && is_digit(bytes[i])
        invariant
            5 <= i <= len,
            len == bytes@.len(),
        decreases len - i,
    {
        i += 1;
    }
    if i > 5 && i < len && bytes[i] == b'/' {
        if bytes[5] == b'0' {
            TilePathError::NonCanonicalInteger
        } else {
            TilePathError::LevelOutOfRange
        }
    } else {
        TilePathError::MalformedSyntax
    }
}

/// Loose parse. The second tuple component is a diagnostic hint (first anomaly noticed) that is
/// reported if the canonical re-encoding later disagrees with the input.
fn parse_tile_path_loose(bytes: &[u8]) -> (out: Result<(TilePath, Option<TilePathError>), TilePathError>)
    ensures
        match out {
            Ok((p, _)) => spec_decode_tile_path(bytes@) == Some(p),
            Err(_) => spec_decode_tile_path(bytes@).is_none(),
        },
{
    let len = bytes.len();
    let mut hint: Option<TilePathError> = None;
    if !has_tile_prefix(bytes) {
        return Err(TilePathError::MalformedSyntax);
    }
    let level: Option<u8>;
    let start: usize;
    if has_entries_marker(bytes) {
        level = None;
        start = 13;
    } else if len >= 7 && bytes[6] == b'/' {
        if !is_digit(bytes[5]) {
            hint = Some(TilePathError::MalformedSyntax);
        }
        level = Some(digit_val(bytes[5]));
        start = 7;
    } else if len >= 8 && bytes[7] == b'/' {
        if !is_digit(bytes[5]) || !is_digit(bytes[6]) {
            hint = Some(TilePathError::MalformedSyntax);
        } else if bytes[5] == b'0' {
            hint = Some(TilePathError::NonCanonicalInteger);
        }
        level = Some(digit_val(bytes[5]) * 10 + digit_val(bytes[6]));
        start = 8;
    } else {
        return Err(classify_level_token(bytes));
    }
    assert(spec_decode_header(bytes@) == Some((level, start as int)));

    let mut pos: usize = start;
    let mut acc: u64 = 0;
    let mut first = true;
    while len - pos >= 5 && bytes[pos] == b'x'
        invariant
            start <= pos <= len,
            len == bytes@.len(),
            spec_decode_header(bytes@) == Some((level, start as int)),
            spec_parse_groups(bytes@, start as int, 0) == spec_parse_groups(bytes@, pos as int, acc as nat),
        decreases len - pos,
    {
        let g = dec3_val(bytes, pos + 1);
        if hint.is_none() {
            if !all_digits3(bytes, pos + 1) || bytes[pos + 4] != b'/' {
                hint = Some(TilePathError::MalformedSyntax);
            } else if first && g == 0 {
                hint = Some(TilePathError::NonCanonicalIndexGroup);
            }
        }
        if acc > (u64::MAX - g) / 1000 {
            proof {
                let s = bytes@;
                let next = (acc as nat) * 1000 + (g as nat);
                lemma_parse_groups_mono(s, pos + 5, next);
                assert(spec_parse_groups(s, pos as int, acc as nat) == spec_parse_groups(s, pos + 5, next));
                let r = spec_parse_groups(s, start as int, 0);
                assert(r.1 >= next);
                assert(r.1 * 1000 + spec_dec3_val(s, r.0) > u64::MAX);
            }
            return Err(TilePathError::IndexOverflow);
        }
        acc = acc * 1000 + g;
        pos += 5;
        first = false;
    }
    if len - pos < 3 {
        return Err(TilePathError::MalformedSyntax);
    }
    let g = dec3_val(bytes, pos);
    if hint.is_none() && !all_digits3(bytes, pos) {
        hint = Some(TilePathError::MalformedSyntax);
    }
    if acc > (u64::MAX - g) / 1000 {
        return Err(TilePathError::IndexOverflow);
    }
    let index = acc * 1000 + g;
    let q = pos + 3;
    let rem = len - q;
    let partial_width: Option<u8> = if rem == 0 {
        None
    } else {
        let w: u32 = match rem {
            4 => digit_val(bytes[q + 3]) as u32,
            5 => (digit_val(bytes[q + 3]) as u32) * 10 + (digit_val(bytes[q + 4]) as u32),
            6 => (digit_val(bytes[q + 3]) as u32) * 100 + (digit_val(bytes[q + 4]) as u32) * 10 + (digit_val(
                bytes[q + 5],
            ) as u32),
            _ => {
                return Err(TilePathError::MalformedSyntax);
            },
        };
        if hint.is_none() {
            let mut digits_ok = true;
            let mut k: usize = q + 3;
            while k < len
                invariant
                    q + 3 <= k <= len,
                    len == bytes@.len(),
                decreases len - k,
            {
                if !is_digit(bytes[k]) {
                    digits_ok = false;
                }
                k += 1;
            }
            if bytes[q] != b'.' || bytes[q + 1] != b'p' || bytes[q + 2] != b'/' || !digits_ok {
                hint = Some(TilePathError::MalformedSyntax);
            } else if rem > 4 && bytes[q + 3] == b'0' {
                hint = Some(TilePathError::NonCanonicalInteger);
            }
        }
        if w > 255 {
            return Err(
                match hint {
                    Some(h) => h,
                    None => TilePathError::InvalidPartialWidth,
                },
            );
        }
        Some(w as u8)
    };
    let path = match level {
        Some(l) => TilePath::HashTile { level: l, index, partial_width },
        None => TilePath::EntryBundle { index, partial_width },
    };
    Ok((path, hint))
}

// ---------------------------------------------------------------------------
// Entry bundle spec decoder and lemmas
// ---------------------------------------------------------------------------

/// One `[len: u16 BE][entry]` frame.
spec fn spec_bundle_frame(e: Seq<u8>) -> Seq<u8> {
    seq![((e.len() / 256) % 256) as u8, (e.len() % 256) as u8] + e
}

/// Total spec-level decoder for exactly `count` frames with no trailing bytes.
spec fn spec_decode_bundle(s: Seq<u8>, count: nat) -> Option<Seq<Seq<u8>>>
    decreases count,
{
    if count == 0 {
        if s.len() == 0 {
            Some(Seq::empty())
        } else {
            None
        }
    } else if s.len() < 2 {
        None
    } else {
        let n = (s[0] as int) * 256 + (s[1] as int);
        if s.len() < 2 + n {
            None
        } else {
            match spec_decode_bundle(s.skip(2 + n), (count - 1) as nat) {
                Some(rest) => Some(seq![s.subrange(2, 2 + n)] + rest),
                None => None,
            }
        }
    }
}

proof fn lemma_encode_bundle_empty()
    ensures
        spec_encode_entry_bundle(Seq::<Seq<u8>>::empty()) == Seq::<u8>::empty(),
{
}

proof fn lemma_encode_bundle_unfold(es: Seq<Seq<u8>>)
    requires
        es.len() > 0,
    ensures
        spec_encode_entry_bundle(es) == spec_bundle_frame(es[0]) + spec_encode_entry_bundle(es.drop_first()),
{
    let head = es[0];
    assert(spec_encode_entry_bundle(es) =~= spec_bundle_frame(head) + spec_encode_entry_bundle(
        es.drop_first(),
    ));
}

proof fn lemma_encode_bundle_push(a: Seq<Seq<u8>>, x: Seq<u8>)
    ensures
        spec_encode_entry_bundle(a.push(x)) == spec_encode_entry_bundle(a) + spec_bundle_frame(x),
    decreases a.len(),
{
    let ax = a.push(x);
    lemma_encode_bundle_unfold(ax);
    if a.len() == 0 {
        lemma_encode_bundle_empty();
        assert(ax.drop_first() =~= Seq::<Seq<u8>>::empty());
        assert(a =~= Seq::<Seq<u8>>::empty());
        assert(spec_encode_entry_bundle(ax) =~= spec_encode_entry_bundle(a) + spec_bundle_frame(x));
    } else {
        lemma_encode_bundle_unfold(a);
        lemma_encode_bundle_push(a.drop_first(), x);
        assert(ax.drop_first() =~= a.drop_first().push(x));
        assert(ax[0] == a[0]);
        assert(spec_encode_entry_bundle(ax) =~= spec_encode_entry_bundle(a) + spec_bundle_frame(x));
    }
}

proof fn lemma_encode_bundle_len(es: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).len() <= MAX_ENTRY_BYTES,
    ensures
        spec_encode_entry_bundle(es).len() <= es.len() * 65537,
    decreases es.len(),
{
    if es.len() == 0 {
        lemma_encode_bundle_empty();
    } else {
        lemma_encode_bundle_unfold(es);
        let tail = es.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).len() <= MAX_ENTRY_BYTES by {
            assert(tail[i] == es[i + 1]);
        }
        lemma_encode_bundle_len(tail);
    }
}

/// Spec decoder inverts the encoder on every sequence of `u16`-sized entries.
proof fn lemma_decode_bundle_complete(es: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < es.len() ==> (#[trigger] es[i]).len() <= MAX_ENTRY_BYTES,
    ensures
        spec_decode_bundle(spec_encode_entry_bundle(es), es.len()) == Some(es),
    decreases es.len(),
{
    let s = spec_encode_entry_bundle(es);
    if es.len() == 0 {
        lemma_encode_bundle_empty();
        assert(es =~= Seq::<Seq<u8>>::empty());
    } else {
        lemma_encode_bundle_unfold(es);
        let head = es[0];
        let tail = es.drop_first();
        assert forall|i: int| 0 <= i < tail.len() implies (#[trigger] tail[i]).len() <= MAX_ENTRY_BYTES by {
            assert(tail[i] == es[i + 1]);
        }
        lemma_decode_bundle_complete(tail);
        let len = head.len();
        let frame = spec_bundle_frame(head);
        let enc_tail = spec_encode_entry_bundle(tail);
        assert(s == frame + enc_tail);
        assert(frame.len() == 2 + len);
        assert(s[0] == frame[0] && s[1] == frame[1]);
        assert(frame[0] == ((len / 256) % 256) as u8);
        assert(frame[1] == (len % 256) as u8);
        let n = (s[0] as int) * 256 + (s[1] as int);
        assert(n == len);
        assert(s.skip(2 + n) =~= enc_tail);
        assert(s.subrange(2, 2 + n) =~= head);
        assert(seq![head] + tail =~= es);
    }
}

/// Anything the spec decoder accepts is a valid-entry-size preimage of the encoder.
proof fn lemma_decode_bundle_sound(s: Seq<u8>, count: nat)
    requires
        spec_decode_bundle(s, count).is_some(),
    ensures
        spec_decode_bundle(s, count).unwrap().len() == count,
        forall|i: int|
            0 <= i < count ==> (#[trigger] spec_decode_bundle(s, count).unwrap()[i]).len() <= MAX_ENTRY_BYTES,
        spec_encode_entry_bundle(spec_decode_bundle(s, count).unwrap()) == s,
    decreases count,
{
    let es = spec_decode_bundle(s, count).unwrap();
    if count == 0 {
        lemma_encode_bundle_empty();
        assert(s =~= Seq::<u8>::empty());
    } else {
        let n = (s[0] as int) * 256 + (s[1] as int);
        let tail_bytes = s.skip(2 + n);
        let rest = spec_decode_bundle(tail_bytes, (count - 1) as nat).unwrap();
        lemma_decode_bundle_sound(tail_bytes, (count - 1) as nat);
        let head = s.subrange(2, 2 + n);
        assert(es == seq![head] + rest);
        assert(es[0] == head);
        assert(es.drop_first() =~= rest);
        assert forall|i: int| 0 <= i < count implies (#[trigger] es[i]).len() <= MAX_ENTRY_BYTES by {
            if i > 0 {
                assert(es[i] == rest[i - 1]);
            }
        }
        lemma_encode_bundle_unfold(es);
        let frame = spec_bundle_frame(head);
        assert(head.len() == n);
        assert(frame[0] == s[0]);
        assert(frame[1] == s[1]);
        assert(frame + tail_bytes =~= s);
    }
}

proof fn lemma_bundle_none_has_no_preimage(s: Seq<u8>, count: nat)
    requires
        spec_decode_bundle(s, count).is_none(),
    ensures
        forall|es: Seq<Seq<u8>>|
            (spec_bundle_valid(es) && es.len() == count) ==> s != spec_encode_entry_bundle(es),
{
    assert forall|es: Seq<Seq<u8>>| (spec_bundle_valid(es) && es.len() == count) implies s
        != spec_encode_entry_bundle(es) by {
        if s == spec_encode_entry_bundle(es) {
            lemma_decode_bundle_complete(es);
        }
    }
}

// ---------------------------------------------------------------------------
// Contract implementation
// ---------------------------------------------------------------------------

impl TileAndBundleContract for VerifiedTlogCore {
    fn tile_partial_width(tree_size: u64, level: u8) -> (w: u8) {
        if level > MAX_TILE_LEVEL_U64 {
            0
        } else {
            let p = pow256_u64(level);
            ((tree_size / p) % 256) as u8
        }
    }

    fn tile_full_count(tree_size: u64, level: u8) -> (count: u64) {
        if level >= MAX_TILE_LEVEL_U64 {
            0
        } else {
            let p = pow256_u64(level + 1);
            tree_size / p
        }
    }

    fn encode_tile_path(path: TilePath) -> (out: Result<Vec<u8>, TilePathError>) {
        let mut out: Vec<u8> = Vec::new();
        let index: u64;
        let partial_width: Option<u8>;
        match path {
            TilePath::HashTile { level, index: i, partial_width: pw } => {
                if level > MAX_TILE_LEVEL_SYNTAX {
                    return Err(TilePathError::LevelOutOfRange);
                }
                push_tile_prefix(&mut out);
                push_dec_u8(&mut out, level);
                out.push(b'/');
                index = i;
                partial_width = pw;
            },
            TilePath::EntryBundle { index: i, partial_width: pw } => {
                push_tile_prefix(&mut out);
                push_entries_marker(&mut out);
                index = i;
                partial_width = pw;
            },
        }
        if let Some(w) = partial_width {
            if w == 0 {
                return Err(TilePathError::InvalidPartialWidth);
            }
        }
        proof {
            assert(out@ =~= spec_tile_header(path));
        }
        push_index_prefix(&mut out, index / 1000);
        push_dec3(&mut out, index % 1000);
        if let Some(w) = partial_width {
            out.push(b'.');
            out.push(b'p');
            out.push(b'/');
            push_dec_u8(&mut out, w);
        }
        proof {
            assert(out@ =~= spec_tile_header(path) + spec_encode_tile_index(index) + spec_encode_partial_suffix(
                partial_width,
            ));
            assert(out@ =~= spec_encode_tile_path(path));
        }
        Ok(out)
    }

    fn decode_tile_path(bytes: &[u8]) -> (out: Result<TilePath, TilePathError>) {
        match parse_tile_path_loose(bytes) {
            Err(e) => {
                proof {
                    assert forall|p: TilePath| spec_tile_path_valid(p) implies bytes@ != spec_encode_tile_path(
                        p,
                    ) by {
                        if bytes@ == spec_encode_tile_path(p) {
                            lemma_tile_path_roundtrip(p);
                        }
                    }
                }
                Err(e)
            },
            Ok((path, hint)) => {
                match Self::encode_tile_path(path) {
                    Err(e) => {
                        proof {
                            assert forall|p: TilePath| spec_tile_path_valid(p) implies bytes@
                                != spec_encode_tile_path(p) by {
                                if bytes@ == spec_encode_tile_path(p) {
                                    lemma_tile_path_roundtrip(p);
                                }
                            }
                        }
                        Err(
                            match hint {
                                Some(h) => h,
                                None => e,
                            },
                        )
                    },
                    Ok(canonical) => {
                        if bytes_eq(canonical.as_slice(), bytes) {
                            Ok(path)
                        } else {
                            proof {
                                assert forall|p: TilePath| spec_tile_path_valid(p) implies bytes@
                                    != spec_encode_tile_path(p) by {
                                    if bytes@ == spec_encode_tile_path(p) {
                                        lemma_tile_path_roundtrip(p);
                                    }
                                }
                            }
                            Err(
                                match hint {
                                    Some(h) => h,
                                    None => TilePathError::MalformedSyntax,
                                },
                            )
                        }
                    },
                }
            },
        }
    }

    fn encode_entry_bundle(entries: &[Vec<u8>]) -> (out: Result<Vec<u8>, BundleError>) {
        let ghost es = entries@.map_values(|v: Vec<u8>| v@);
        let count = entries.len();
        if count == 0 {
            return Err(BundleError::EmptyBundle);
        }
        if count > TILE_WIDTH {
            return Err(BundleError::TooManyEntries);
        }
        let mut out: Vec<u8> = Vec::new();
        let mut i: usize = 0;
        proof {
            lemma_encode_bundle_empty();
            assert(es.take(0) =~= Seq::<Seq<u8>>::empty());
        }
        while i < count
            invariant
                i <= count,
                count == entries@.len(),
                count <= TILE_WIDTH,
                es == entries@.map_values(|v: Vec<u8>| v@),
                out@ == spec_encode_entry_bundle(es.take(i as int)),
                out@.len() <= i * 65537,
                forall|j: int| 0 <= j < i ==> (#[trigger] es[j]).len() <= MAX_ENTRY_BYTES,
            decreases count - i,
        {
            let entry = &entries[i];
            let n = entry.len();
            if n > MAX_ENTRY_BYTES {
                proof {
                    assert(es[i as int].len() > MAX_ENTRY_BYTES);
                }
                return Err(BundleError::EntryTooLarge);
            }
            let ghost before = out@;
            out.push((n / 256) as u8);
            out.push((n % 256) as u8);
            out.extend_from_slice(entry.as_slice());
            proof {
                let e = es[i as int];
                assert(e == entry@);
                lemma_encode_bundle_push(es.take(i as int), e);
                assert(es.take(i + 1) =~= es.take(i as int).push(e));
                assert(out@ =~= before + spec_bundle_frame(e));
            }
            i += 1;
        }
        proof {
            assert(es.take(count as int) =~= es);
        }
        Ok(out)
    }

    fn decode_entry_bundle(bytes: &[u8], expected_count: usize) -> (out: Result<Vec<Vec<u8>>, BundleError>) {
        let len = bytes.len();
        if expected_count == 0 {
            return Err(BundleError::EmptyBundle);
        }
        if expected_count > TILE_WIDTH {
            return Err(BundleError::TooManyEntries);
        }
        if len > MAX_BUNDLE_BYTES {
            proof {
                assert forall|es: Seq<Seq<u8>>|
                    (spec_bundle_valid(es) && es.len() == expected_count as nat) implies bytes@
                    != spec_encode_entry_bundle(es) by {
                    lemma_encode_bundle_len(es);
                }
            }
            return Err(BundleError::BundleTooLarge);
        }
        let mut entries: Vec<Vec<u8>> = Vec::new();
        let mut pos: usize = 0;
        let mut i: usize = 0;
        proof {
            assert(bytes@.skip(0) =~= bytes@);
            let done = entries@.map_values(|v: Vec<u8>| v@);
            assert(done =~= Seq::<Seq<u8>>::empty());
            match spec_decode_bundle(bytes@, expected_count as nat) {
                Some(rest) => {
                    assert(done + rest =~= rest);
                },
                None => {},
            }
        }
        while i < expected_count
            invariant
                i <= expected_count,
                pos <= len,
                len == bytes@.len(),
                entries@.len() == i,
                spec_decode_bundle(bytes@, expected_count as nat) == match spec_decode_bundle(
                    bytes@.skip(pos as int),
                    (expected_count - i) as nat,
                ) {
                    Some(rest) => Some(entries@.map_values(|v: Vec<u8>| v@) + rest),
                    None => None,
                },
            decreases expected_count - i,
        {
            let ghost tail = bytes@.skip(pos as int);
            if len - pos < 2 {
                proof {
                    lemma_bundle_none_has_no_preimage(bytes@, expected_count as nat);
                }
                return Err(BundleError::TruncatedHeader);
            }
            let n = (bytes[pos] as usize) * 256 + (bytes[pos + 1] as usize);
            proof {
                assert(tail[0] == bytes@[pos as int]);
                assert(tail[1] == bytes@[pos + 1]);
            }
            if len - pos - 2 < n {
                proof {
                    lemma_bundle_none_has_no_preimage(bytes@, expected_count as nat);
                }
                return Err(BundleError::TruncatedEntry);
            }
            let mut entry: Vec<u8> = Vec::with_capacity(n);
            entry.extend_from_slice(&bytes[pos + 2..pos + 2 + n]);
            proof {
                let done = entries@.map_values(|v: Vec<u8>| v@);
                assert(entry@ =~= tail.subrange(2, 2 + n));
                assert(tail.skip(2 + n) =~= bytes@.skip(pos + 2 + n));
                let done2 = entries@.push(entry).map_values(|v: Vec<u8>| v@);
                assert(done2 =~= done.push(entry@));
                match spec_decode_bundle(bytes@.skip(pos + 2 + n), (expected_count - i - 1) as nat) {
                    Some(rest) => {
                        assert(done + (seq![entry@] + rest) =~= done2 + rest);
                    },
                    None => {},
                }
            }
            entries.push(entry);
            pos += 2 + n;
            i += 1;
        }
        if pos != len {
            proof {
                lemma_bundle_none_has_no_preimage(bytes@, expected_count as nat);
            }
            return Err(BundleError::EntryCountMismatch);
        }
        proof {
            let done = entries@.map_values(|v: Vec<u8>| v@);
            assert(bytes@.skip(pos as int).len() == 0);
            assert(done + Seq::<Seq<u8>>::empty() =~= done);
            lemma_decode_bundle_sound(bytes@, expected_count as nat);
            assert(spec_bundle_valid(done));
        }
        Ok(entries)
    }
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    type Core = VerifiedTlogCore;

    fn hash_tile(level: u8, index: u64, partial_width: Option<u8>) -> TilePath {
        TilePath::HashTile {
            level,
            index,
            partial_width,
        }
    }

    fn entry_bundle(index: u64, partial_width: Option<u8>) -> TilePath {
        TilePath::EntryBundle {
            index,
            partial_width,
        }
    }

    fn assert_path_roundtrip(path: TilePath, text: &str) {
        assert_eq!(
            Core::encode_tile_path(path).as_deref(),
            Ok(text.as_bytes()),
            "encode {text}"
        );
        assert_eq!(
            Core::decode_tile_path(text.as_bytes()),
            Ok(path),
            "decode {text}"
        );
    }

    #[test]
    fn tile_path_c2sp_examples_roundtrip() {
        assert_path_roundtrip(hash_tile(0, 1_234_067, None), "tile/0/x001/x234/067");
        assert_path_roundtrip(hash_tile(0, 0, None), "tile/0/000");
        assert_path_roundtrip(hash_tile(1, 0, Some(1)), "tile/1/000.p/1");
        assert_path_roundtrip(hash_tile(63, 999, Some(255)), "tile/63/999.p/255");
        assert_path_roundtrip(hash_tile(7, 1000, Some(42)), "tile/7/x001/000.p/42");
        assert_path_roundtrip(hash_tile(0, 1_000_000, None), "tile/0/x001/x000/000");
        assert_path_roundtrip(entry_bundle(0, Some(5)), "tile/entries/000.p/5");
        assert_path_roundtrip(entry_bundle(1_234_067, None), "tile/entries/x001/x234/067");
        assert_path_roundtrip(
            hash_tile(0, u64::MAX, None),
            "tile/0/x018/x446/x744/x073/x709/x551/615",
        );
    }

    #[test]
    fn tile_path_encode_rejects_invalid_paths() {
        assert_eq!(
            Core::encode_tile_path(hash_tile(64, 0, None)),
            Err(TilePathError::LevelOutOfRange)
        );
        assert_eq!(
            Core::encode_tile_path(hash_tile(0, 0, Some(0))),
            Err(TilePathError::InvalidPartialWidth)
        );
        assert_eq!(
            Core::encode_tile_path(entry_bundle(0, Some(0))),
            Err(TilePathError::InvalidPartialWidth)
        );
    }

    #[test]
    fn tile_path_decode_error_variants() {
        let cases: &[(&str, TilePathError)] = &[
            ("tile/0/x000/001", TilePathError::NonCanonicalIndexGroup),
            ("tile/64/000", TilePathError::LevelOutOfRange),
            ("tile/100/000", TilePathError::LevelOutOfRange),
            ("tile/00/000", TilePathError::NonCanonicalInteger),
            ("tile/007/000", TilePathError::NonCanonicalInteger),
            ("tile/0/000.p/0", TilePathError::InvalidPartialWidth),
            ("tile/0/000.p/256", TilePathError::InvalidPartialWidth),
            ("tile/0/000.p/999", TilePathError::InvalidPartialWidth),
            ("tile/0/000.p/05", TilePathError::NonCanonicalInteger),
            (
                "tile/0/x018/x446/x744/x073/x709/x551/616",
                TilePathError::IndexOverflow,
            ),
            (
                "tile/0/x999/x999/x999/x999/x999/x999/x999/999",
                TilePathError::IndexOverflow,
            ),
            ("", TilePathError::MalformedSyntax),
            ("tile/", TilePathError::MalformedSyntax),
            ("tile/0/", TilePathError::MalformedSyntax),
            ("tile/0/00", TilePathError::MalformedSyntax),
            ("tile/0/0000", TilePathError::MalformedSyntax),
            ("tile/0/001/002", TilePathError::MalformedSyntax),
            ("tile/0/x001/02", TilePathError::MalformedSyntax),
            ("tile/0/x001x002", TilePathError::MalformedSyntax),
            ("tile/0/00a", TilePathError::MalformedSyntax),
            ("tile/a/000", TilePathError::MalformedSyntax),
            ("tile//000", TilePathError::MalformedSyntax),
            ("tile/0/000.p/", TilePathError::MalformedSyntax),
            ("tile/0/000.q/5", TilePathError::MalformedSyntax),
            ("tile/0/000.p/5x", TilePathError::MalformedSyntax),
            ("tile/0/000/", TilePathError::MalformedSyntax),
            ("Tile/0/000", TilePathError::MalformedSyntax),
            ("tile/entries/", TilePathError::MalformedSyntax),
            ("tile/entry/000", TilePathError::MalformedSyntax),
            (
                "tile/entries/x000/000",
                TilePathError::NonCanonicalIndexGroup,
            ),
        ];
        for (text, expected) in cases {
            assert_eq!(
                Core::decode_tile_path(text.as_bytes()),
                Err(*expected),
                "decode {text:?}"
            );
        }
    }

    #[test]
    fn tile_geometry_at_256_boundaries() {
        assert_eq!(Core::tile_partial_width(256, 0), 0);
        assert_eq!(Core::tile_full_count(256, 0), 1);
        assert_eq!(Core::tile_partial_width(256, 1), 1);
        assert_eq!(Core::tile_full_count(256, 1), 0);
        assert_eq!(Core::tile_partial_width(70_000, 0), (70_000u64 % 256) as u8);
        assert_eq!(Core::tile_full_count(70_000, 0), 70_000 / 256);
        assert_eq!(
            Core::tile_partial_width(70_000, 1),
            (70_000u64 / 256 % 256) as u8
        );
        assert_eq!(Core::tile_full_count(70_000, 1), 70_000 / 65_536);
        assert_eq!(Core::tile_partial_width(u64::MAX, 7), 255);
        assert_eq!(Core::tile_full_count(u64::MAX, 6), 255);
        assert_eq!(Core::tile_full_count(u64::MAX, 7), 0);
        assert_eq!(Core::tile_partial_width(u64::MAX, 8), 0);
        assert_eq!(Core::tile_full_count(u64::MAX, 200), 0);
    }

    #[test]
    fn entry_bundle_roundtrip() {
        let entries = vec![vec![0x41, 0x42], Vec::new(), vec![7u8; 300]];
        let encoded = Core::encode_entry_bundle(&entries).expect("valid bundle");
        let mut expected = vec![0u8, 2, 0x41, 0x42, 0, 0, 1, 44];
        expected.extend_from_slice(&[7u8; 300]);
        assert_eq!(encoded, expected);
        assert_eq!(Core::decode_entry_bundle(&encoded, 3), Ok(entries));
    }

    #[test]
    fn entry_bundle_encode_rejections() {
        assert_eq!(
            Core::encode_entry_bundle(&[]),
            Err(BundleError::EmptyBundle)
        );
        assert_eq!(
            Core::encode_entry_bundle(&vec![Vec::new(); 257]),
            Err(BundleError::TooManyEntries)
        );
        assert_eq!(
            Core::encode_entry_bundle(&[vec![0u8; 65_536]]),
            Err(BundleError::EntryTooLarge)
        );
        let max = vec![vec![1u8; 65_535]];
        let encoded = Core::encode_entry_bundle(&max).expect("max-size entry");
        assert_eq!(&encoded[..2], &[0xFF, 0xFF]);
        assert_eq!(Core::decode_entry_bundle(&encoded, 1), Ok(max));
        assert!(Core::encode_entry_bundle(&vec![Vec::new(); 256]).is_ok());
    }

    #[test]
    fn entry_bundle_decode_rejections() {
        let encoded = [0u8, 2, 0x41, 0x42, 0, 1, 0x43];
        assert_eq!(
            Core::decode_entry_bundle(&encoded, 2),
            Ok(vec![vec![0x41, 0x42], vec![0x43]])
        );
        assert_eq!(
            Core::decode_entry_bundle(&encoded, 0),
            Err(BundleError::EmptyBundle)
        );
        assert_eq!(
            Core::decode_entry_bundle(&encoded, 257),
            Err(BundleError::TooManyEntries)
        );
        // Trailing bytes after the expected number of frames.
        assert_eq!(
            Core::decode_entry_bundle(&encoded, 1),
            Err(BundleError::EntryCountMismatch)
        );
        // Input exhausted before the expected number of frames.
        assert_eq!(
            Core::decode_entry_bundle(&encoded, 3),
            Err(BundleError::TruncatedHeader)
        );
        assert_eq!(
            Core::decode_entry_bundle(&encoded[..6], 2),
            Err(BundleError::TruncatedEntry)
        );
        assert_eq!(
            Core::decode_entry_bundle(&encoded[..5], 2),
            Err(BundleError::TruncatedHeader)
        );
        assert_eq!(
            Core::decode_entry_bundle(&[], 1),
            Err(BundleError::TruncatedHeader)
        );
        assert_eq!(
            Core::decode_entry_bundle(&vec![0u8; MAX_BUNDLE_BYTES + 1], 256),
            Err(BundleError::BundleTooLarge)
        );
    }
}
