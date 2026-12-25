//! RFC 9162 Merkle tree proofs and verifiers (`T1..T7`) for [`VerifiedTlogCore`].
//!
//! Layout:
//! - power-of-two / `spec_lp2` arithmetic (T1),
//! - range lemmas over `spec_mth` and `spec_frontier`,
//! - completeness (T2, T4) and collision-extraction soundness (T3, T5) inductions,
//! - frontier fold / peak-count / last-peak lemmas (T6),
//! - exec verifiers and the O(log n) frontier append refined to the locked specs.

use crate::contract::*;
use crate::spec::*;
use crate::VerifiedTlogCore;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Powers of two and `spec_lp2` (T1)
// ---------------------------------------------------------------------------

proof fn lemma_pow2_double(a: nat)
    requires
        spec_is_pow2(a),
    ensures
        spec_is_pow2(2 * a),
        a >= 1,
{
    assert((2 * a) / 2 == a);
}

/// Two distinct powers of two are at least a factor of two apart.
proof fn lemma_pow2_gap(a: nat, b: nat)
    requires
        spec_is_pow2(a),
        spec_is_pow2(b),
        a < b,
    ensures
        2 * a <= b,
    decreases b,
{
    if a != 1 {
        lemma_pow2_gap(a / 2, b / 2);
    }
}

/// A smaller power of two divides a larger one an even number of times.
proof fn lemma_pow2_factor(a: nat, b: nat) -> (t: nat)
    requires
        spec_is_pow2(a),
        spec_is_pow2(b),
        a < b,
    ensures
        b == 2 * (t * a),
        t >= 1,
    decreases a,
{
    if a == 1 {
        let t = b / 2;
        assert(t * 1 == t);
        t
    } else {
        let t = lemma_pow2_factor(a / 2, b / 2);
        assert(t * a == 2 * (t * (a / 2))) by (nonlinear_arith)
            requires
                a == 2 * (a / 2),
        ;
        t
    }
}

/// An odd multiple of a power of two is itself a power of two only when the multiplier is one.
proof fn lemma_pow2_odd_multiple(s: nat, c: nat)
    requires
        spec_is_pow2(c),
        spec_is_pow2(s * c),
        s % 2 == 1,
    ensures
        s == 1,
    decreases c,
{
    if c == 1 {
        assert(s * 1 == s);
    } else {
        let half = c / 2;
        assert(s * c == 2 * (s * half)) by (nonlinear_arith)
            requires
                c == 2 * half,
        ;
        assert(s * half >= 1) by (nonlinear_arith)
            requires
                s >= 1,
                half >= 1,
        ;
        assert((s * c) / 2 == s * half);
        lemma_pow2_odd_multiple(s, half);
    }
}

proof fn lemma_lp2_props(n: nat)
    requires
        n >= 2,
    ensures
        spec_is_pow2(spec_lp2(n)),
        0 < spec_lp2(n) < n,
        n <= 2 * spec_lp2(n),
    decreases n,
{
    if n > 2 {
        let m = ((n + 1) / 2) as nat;
        lemma_lp2_props(m);
        lemma_pow2_double(spec_lp2(m));
    }
}

proof fn lemma_lp2_unique(n: nat, k: nat)
    requires
        n >= 2,
        spec_is_pow2(k),
        k < n,
        n <= 2 * k,
    ensures
        spec_lp2(n) == k,
{
    lemma_lp2_props(n);
    let l = spec_lp2(n);
    if l < k {
        lemma_pow2_gap(l, k);
    } else if k < l {
        lemma_pow2_gap(k, l);
    }
}

// ---------------------------------------------------------------------------
// Node preimages, collisions, and `spec_mth` range lemmas
// ---------------------------------------------------------------------------

/// `0x01 || a || b == 0x01 || c || d` forces `a == c && b == d` (both halves are 32 bytes).
pub(crate) proof fn lemma_node_preimage_injective(a: Hash32, b: Hash32, c: Hash32, d: Hash32)
    requires
        spec_node_preimage(a, b) == spec_node_preimage(c, d),
    ensures
        a == c,
        b == d,
{
    let p = spec_node_preimage(a, b);
    let q = spec_node_preimage(c, d);
    assert forall|i: int| 0 <= i < 32 implies a.0[i] == c.0[i] by {
        assert(p[1 + i] == a.0@[i]);
        assert(q[1 + i] == c.0@[i]);
    }
    assert forall|i: int| 0 <= i < 32 implies b.0[i] == d.0[i] by {
        assert(p[33 + i] == b.0@[i]);
        assert(q[33 + i] == d.0@[i]);
    }
    assert(a.0 =~= c.0);
    assert(b.0 =~= d.0);
}

pub(crate) proof fn lemma_collision_mono(
    a: Set<Seq<u8>>,
    b: Set<Seq<u8>>,
    a2: Set<Seq<u8>>,
    b2: Set<Seq<u8>>,
)
    requires
        spec_collision_between(a, b),
        a.subset_of(a2),
        b.subset_of(b2),
    ensures
        spec_collision_between(a2, b2),
{
    let (x, y) = choose|x: Seq<u8>, y: Seq<u8>|
        #![trigger a.contains(x), b.contains(y)]
        a.contains(x) && b.contains(y) && x != y && spec_sha256(x) == spec_sha256(y);
    assert(a2.contains(x) && b2.contains(y) && x != y && spec_sha256(x) == spec_sha256(y));
}

/// `spec_mth` over `[lo, hi)` only depends on the leaves inside that range.
proof fn lemma_mth_agree(s1: Seq<Hash32>, s2: Seq<Hash32>, lo: nat, hi: nat)
    requires
        hi <= s1.len(),
        hi <= s2.len(),
        forall|i: int| lo <= i < hi ==> s1[i] == s2[i],
    ensures
        spec_mth(s1, lo, hi) == spec_mth(s2, lo, hi),
    decreases hi - lo,
{
    if lo < hi && hi - lo > 1 {
        let k = spec_lp2((hi - lo) as nat);
        if !(k == 0 || k >= hi - lo) {
            lemma_mth_agree(s1, s2, lo, lo + k);
            lemma_mth_agree(s1, s2, lo + k, hi);
        }
    }
}

/// Splitting `[lo, hi)` at any power of two `k` with `k < hi - lo <= 2k` is the RFC 9162 split.
proof fn lemma_mth_split(lh: Seq<Hash32>, lo: nat, k: nat, hi: nat)
    requires
        spec_is_pow2(k),
        lo + k < hi,
        hi <= lh.len(),
        hi - lo <= 2 * k,
    ensures
        spec_mth(lh, lo, hi) == spec_node_hash(spec_mth(lh, lo, lo + k), spec_mth(lh, lo + k, hi)),
        spec_lp2((hi - lo) as nat) == k,
{
    lemma_pow2_double(k);
    lemma_lp2_unique((hi - lo) as nat, k);
}

// ---------------------------------------------------------------------------
// T2 / T3: inclusion completeness and collision-extraction soundness
// ---------------------------------------------------------------------------

proof fn lemma_inclusion_complete(lh: Seq<Hash32>, lo: nat, hi: nat, index: nat)
    requires
        lo <= index < hi,
        hi <= lh.len(),
    ensures
        spec_inclusion_root(
            (index - lo) as nat,
            (hi - lo) as nat,
            lh[index as int],
            spec_incl_path(lh, lo, hi, index),
        ) == Some(spec_mth(lh, lo, hi)),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if n != 1 {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        if index < lo + k {
            lemma_inclusion_complete(lh, lo, lo + k, index);
            let sub = spec_incl_path(lh, lo, lo + k, index);
            let sib = spec_mth(lh, lo + k, hi);
            assert(sub.push(sib).drop_last() =~= sub);
        } else {
            lemma_inclusion_complete(lh, lo + k, hi, index);
            let sub = spec_incl_path(lh, lo + k, hi, index);
            let sib = spec_mth(lh, lo, lo + k);
            assert(sub.push(sib).drop_last() =~= sub);
        }
    }
}

proof fn lemma_inclusion_sound(
    lh: Seq<Hash32>,
    lo: nat,
    hi: nat,
    index: nat,
    leaf_hash: Hash32,
    proof: Seq<Hash32>,
)
    requires
        lo <= index < hi,
        hi <= lh.len(),
        spec_inclusion_root((index - lo) as nat, (hi - lo) as nat, leaf_hash, proof) == Some(
            spec_mth(lh, lo, hi),
        ),
    ensures
        leaf_hash == lh[index as int] || spec_collision_between(
            spec_inclusion_preimages((index - lo) as nat, (hi - lo) as nat, leaf_hash, proof),
            spec_tree_preimages(lh, lo, hi),
        ),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    let i = (index - lo) as nat;
    if n != 1 {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        let sibling = proof.last();
        let rest = proof.drop_last();
        let l = spec_mth(lh, lo, lo + k);
        let r = spec_mth(lh, lo + k, hi);
        let y = spec_node_preimage(l, r);
        let big_a = spec_inclusion_preimages(i, n, leaf_hash, proof);
        let big_b = spec_tree_preimages(lh, lo, hi);
        assert(big_b.contains(y));
        if i < k {
            let left_hash = spec_inclusion_root(i, k, leaf_hash, rest).unwrap();
            let x = spec_node_preimage(left_hash, sibling);
            assert(big_a.contains(x));
            if x == y {
                lemma_node_preimage_injective(left_hash, sibling, l, r);
                lemma_inclusion_sound(lh, lo, lo + k, index, leaf_hash, rest);
                if leaf_hash != lh[index as int] {
                    lemma_collision_mono(
                        spec_inclusion_preimages(i, k, leaf_hash, rest),
                        spec_tree_preimages(lh, lo, lo + k),
                        big_a,
                        big_b,
                    );
                }
            } else {
                assert(spec_sha256(x) == spec_sha256(y));
            }
        } else {
            let i2 = (i - k) as nat;
            let n2 = (n - k) as nat;
            let right_hash = spec_inclusion_root(i2, n2, leaf_hash, rest).unwrap();
            let x = spec_node_preimage(sibling, right_hash);
            assert(big_a.contains(x));
            if x == y {
                lemma_node_preimage_injective(sibling, right_hash, l, r);
                lemma_inclusion_sound(lh, lo + k, hi, index, leaf_hash, rest);
                if leaf_hash != lh[index as int] {
                    lemma_collision_mono(
                        spec_inclusion_preimages(i2, n2, leaf_hash, rest),
                        spec_tree_preimages(lh, lo + k, hi),
                        big_a,
                        big_b,
                    );
                }
            } else {
                assert(spec_sha256(x) == spec_sha256(y));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// T4 / T5: consistency completeness and collision-extraction soundness
// ---------------------------------------------------------------------------

proof fn lemma_consistency_complete(
    lh: Seq<Hash32>,
    lo: nat,
    hi: nat,
    m: nat,
    complete: bool,
    known: Hash32,
)
    requires
        lo < hi,
        hi <= lh.len(),
        0 < m <= hi - lo,
        complete ==> known == spec_mth(lh, lo, lo + m),
    ensures
        spec_consistency_sub(
            m,
            (hi - lo) as nat,
            complete,
            known,
            spec_cons_proof(lh, lo, hi, m, complete),
        ) == Some((spec_mth(lh, lo, lo + m), spec_mth(lh, lo, hi))),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if m != n {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        if m <= k {
            lemma_consistency_complete(lh, lo, lo + k, m, complete, known);
            let sub = spec_cons_proof(lh, lo, lo + k, m, complete);
            let sib = spec_mth(lh, lo + k, hi);
            assert(sub.push(sib).drop_last() =~= sub);
        } else {
            let m2 = (m - k) as nat;
            lemma_consistency_complete(lh, lo + k, hi, m2, false, known);
            let sub = spec_cons_proof(lh, lo + k, hi, m2, false);
            let sib = spec_mth(lh, lo, lo + k);
            assert(sub.push(sib).drop_last() =~= sub);
            lemma_mth_split(lh, lo, k, lo + m);
        }
    }
}

proof fn lemma_consistency_sound(
    lh: Seq<Hash32>,
    lo: nat,
    hi: nat,
    m: nat,
    complete: bool,
    known: Hash32,
    proof: Seq<Hash32>,
    o: Hash32,
)
    requires
        lo < hi,
        hi <= lh.len(),
        0 < m <= hi - lo,
        spec_consistency_sub(m, (hi - lo) as nat, complete, known, proof) == Some(
            (o, spec_mth(lh, lo, hi)),
        ),
    ensures
        o == spec_mth(lh, lo, lo + m) || spec_collision_between(
            spec_consistency_preimages(m, (hi - lo) as nat, complete, known, proof),
            spec_tree_preimages(lh, lo, hi),
        ),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if m != n {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        let sibling = proof.last();
        let rest = proof.drop_last();
        let l = spec_mth(lh, lo, lo + k);
        let r = spec_mth(lh, lo + k, hi);
        let y = spec_node_preimage(l, r);
        let big_a = spec_consistency_preimages(m, n, complete, known, proof);
        let big_b = spec_tree_preimages(lh, lo, hi);
        assert(big_b.contains(y));
        if m <= k {
            let sub = spec_consistency_sub(m, k, complete, known, rest).unwrap();
            let x = spec_node_preimage(sub.1, sibling);
            assert(big_a.contains(x));
            if x == y {
                lemma_node_preimage_injective(sub.1, sibling, l, r);
                lemma_consistency_sound(lh, lo, lo + k, m, complete, known, rest, o);
                if o != spec_mth(lh, lo, lo + m) {
                    lemma_collision_mono(
                        spec_consistency_preimages(m, k, complete, known, rest),
                        spec_tree_preimages(lh, lo, lo + k),
                        big_a,
                        big_b,
                    );
                }
            } else {
                assert(spec_sha256(x) == spec_sha256(y));
            }
        } else {
            let m2 = (m - k) as nat;
            let n2 = (n - k) as nat;
            let sub = spec_consistency_sub(m2, n2, false, known, rest).unwrap();
            let x = spec_node_preimage(sibling, sub.1);
            assert(big_a.contains(x));
            if x == y {
                lemma_node_preimage_injective(sibling, sub.1, l, r);
                lemma_consistency_sound(lh, lo + k, hi, m2, false, known, rest, sub.0);
                if sub.0 == spec_mth(lh, lo + k, lo + m) {
                    lemma_mth_split(lh, lo, k, lo + m);
                } else {
                    lemma_collision_mono(
                        spec_consistency_preimages(m2, n2, false, known, rest),
                        spec_tree_preimages(lh, lo + k, hi),
                        big_a,
                        big_b,
                    );
                }
            } else {
                assert(spec_sha256(x) == spec_sha256(y));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// T6: canonical frontier lemmas
// ---------------------------------------------------------------------------

spec fn spec_two_pow(j: nat) -> nat
    decreases j,
{
    if j == 0 {
        1
    } else {
        2 * spec_two_pow((j - 1) as nat)
    }
}

proof fn lemma_two_pow_is_pow2(j: nat)
    ensures
        spec_is_pow2(spec_two_pow(j)),
    decreases j,
{
    if j > 0 {
        lemma_two_pow_is_pow2((j - 1) as nat);
        lemma_pow2_double(spec_two_pow((j - 1) as nat));
    }
}

proof fn lemma_frontier_nonempty(lh: Seq<Hash32>, lo: nat, hi: nat)
    requires
        lo < hi,
        hi <= lh.len(),
    ensures
        spec_frontier(lh, lo, hi).len() >= 1,
{
    let n = (hi - lo) as nat;
    if !spec_is_pow2(n) {
        lemma_lp2_props(n);
    }
}

/// `spec_frontier` over `[lo, hi)` only depends on the leaves inside that range.
proof fn lemma_frontier_agree(s1: Seq<Hash32>, s2: Seq<Hash32>, lo: nat, hi: nat)
    requires
        hi <= s1.len(),
        hi <= s2.len(),
        forall|i: int| lo <= i < hi ==> s1[i] == s2[i],
    ensures
        spec_frontier(s1, lo, hi) == spec_frontier(s2, lo, hi),
    decreases hi - lo,
{
    if lo < hi {
        let n = (hi - lo) as nat;
        lemma_mth_agree(s1, s2, lo, hi);
        if !spec_is_pow2(n) {
            let k = spec_lp2(n);
            if !(k == 0 || k >= n) {
                lemma_mth_agree(s1, s2, lo, lo + k);
                lemma_frontier_agree(s1, s2, lo + k, hi);
            }
        }
    }
}

/// Right-to-left fold of the canonical peaks is the RFC 9162 Merkle Tree Hash of the range.
pub(crate) proof fn lemma_frontier_fold(lh: Seq<Hash32>, lo: nat, hi: nat)
    requires
        lo <= hi,
        hi <= lh.len(),
    ensures
        spec_frontier_root(spec_frontier(lh, lo, hi)) == spec_mth(lh, lo, hi),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if lo < hi && !spec_is_pow2(n) {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        let rest = spec_frontier(lh, lo + k, hi);
        let f = seq![spec_mth(lh, lo, lo + k)] + rest;
        lemma_frontier_nonempty(lh, lo + k, hi);
        lemma_frontier_fold(lh, lo + k, hi);
        assert(f.drop_first() =~= rest);
        assert(f[0] == spec_mth(lh, lo, lo + k));
    }
}

/// A range shorter than `2^j` has at most `j` canonical peaks.
proof fn lemma_frontier_len(lh: Seq<Hash32>, lo: nat, hi: nat, j: nat)
    requires
        lo <= hi,
        hi <= lh.len(),
        hi - lo < spec_two_pow(j),
    ensures
        spec_frontier(lh, lo, hi).len() <= j,
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if lo < hi && !spec_is_pow2(n) {
        lemma_lp2_props(n);
        let k = spec_lp2(n);
        lemma_two_pow_is_pow2(j);
        lemma_pow2_gap(k, spec_two_pow(j));
        lemma_pow2_double(k);
        lemma_frontier_len(lh, lo + k, hi, (j - 1) as nat);
    }
}

/// If `hi - lo == s * c` with `c` a power of two and `s` odd, the last (smallest) canonical peak
/// of `[lo, hi)` is exactly the complete subtree over the final `c` leaves.
proof fn lemma_frontier_last_peak(lh: Seq<Hash32>, lo: nat, hi: nat, s: nat, c: nat)
    requires
        lo < hi,
        hi <= lh.len(),
        spec_is_pow2(c),
        s % 2 == 1,
        hi - lo == s * c,
    ensures
        c <= hi - lo,
        spec_frontier(lh, lo, hi) == spec_frontier(lh, lo, (hi - c) as nat).push(
            spec_mth(lh, (hi - c) as nat, hi),
        ),
    decreases hi - lo,
{
    let m = (hi - lo) as nat;
    let x = spec_mth(lh, (hi - c) as nat, hi);
    assert(s * c >= c) by (nonlinear_arith)
        requires
            s >= 1,
    ;
    if spec_is_pow2(m) {
        lemma_pow2_odd_multiple(s, c);
        assert(1 * c == c);
        assert(spec_frontier(lh, lo, lo) =~= Seq::<Hash32>::empty());
        assert(seq![x] =~= Seq::<Hash32>::empty().push(x));
    } else {
        lemma_lp2_props(m);
        let k = spec_lp2(m);
        lemma_pow2_double(c);
        if k < c {
            lemma_pow2_gap(k, c);
        }
        if c == k {
            assert(s == 1 ==> s * k == k);
            assert(s >= 3 ==> s * k >= 3 * k) by (nonlinear_arith);
        }
        assert(c < k);
        let t = lemma_pow2_factor(c, k);
        let s2 = s - 2 * t;
        assert(s * c - 2 * (t * c) == s2 * c) by (nonlinear_arith)
            requires
                s2 == s - 2 * t,
        ;
        assert(s2 >= 1) by (nonlinear_arith)
            requires
                s2 * c > 0,
                c >= 1,
        ;
        lemma_frontier_last_peak(lh, lo + k, hi, s2 as nat, c);
        let p = spec_mth(lh, lo, lo + k);
        let tail = spec_frontier(lh, lo + k, (hi - c) as nat);
        let m2 = (m - c) as nat;
        if m2 == k {
            assert(tail =~= Seq::<Hash32>::empty());
        } else {
            if spec_is_pow2(m2) {
                lemma_pow2_gap(k, m2);
            }
            lemma_lp2_unique(m2, k);
        }
        assert(spec_frontier(lh, lo, (hi - c) as nat) =~= seq![p] + tail);
        assert(seq![p] + tail.push(x) =~= (seq![p] + tail).push(x));
    }
}

/// `frontier` is the canonical frontier of exactly these leaves.
pub open spec fn spec_frontier_tracks(frontier: Frontier, leaves: Seq<Hash32>) -> bool {
    &&& frontier.tree_size as nat == leaves.len()
    &&& frontier.hashes@ == spec_frontier(leaves, 0, leaves.len())
}

/// Number of canonical peaks of an `n`-leaf tree: one per one-bit of `n`.
/// Seven leaves have three peaks, over 4, 2 and 1 leaves.
pub open spec fn spec_peak_count(n: nat) -> nat
    decreases n,
{
    if n == 0 {
        0
    } else {
        n % 2 + spec_peak_count(n / 2)
    }
}

/// Splitting off the largest peak removes exactly one one-bit.
pub(crate) proof fn lemma_peak_count_split(k: nat, rest: nat)
    requires
        spec_is_pow2(k),
        rest < k,
    ensures
        spec_peak_count(k + rest) == 1 + spec_peak_count(rest),
    decreases k,
{
    if k == 1 {
        assert(spec_peak_count(1) == 1 + spec_peak_count(0));
    } else {
        lemma_peak_count_split(k / 2, rest / 2);
        assert((k + rest) / 2 == k / 2 + rest / 2);
    }
}

proof fn lemma_peak_count_positive(n: nat)
    requires
        n > 0,
    ensures
        spec_peak_count(n) >= 1,
    decreases n,
{
    if n > 1 {
        lemma_peak_count_positive(n / 2);
    }
}

/// A size that is not a power of two is its largest peak `k` plus a smaller, nonempty rest.
pub(crate) proof fn lemma_largest_peak(n: nat) -> (k: nat)
    requires
        n > 0,
        !spec_is_pow2(n),
    ensures
        k == spec_lp2(n),
        0 < k < n,
        n - k < k,
        spec_peak_count(n) == 1 + spec_peak_count((n - k) as nat),
        spec_peak_count((n - k) as nat) >= 1,
{
    lemma_lp2_props(n);
    let k = spec_lp2(n);
    lemma_pow2_double(k);
    lemma_peak_count_split(k, (n - k) as nat);
    lemma_peak_count_positive((n - k) as nat);
    k
}

/// `spec_peak_count` counts the peaks of `spec_frontier`.
pub(crate) proof fn lemma_frontier_peak_count(leaves: Seq<Hash32>, lo: nat, hi: nat)
    requires
        lo <= hi <= leaves.len(),
    ensures
        spec_frontier(leaves, lo, hi).len() == spec_peak_count((hi - lo) as nat),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if n > 0 {
        if spec_is_pow2(n) {
            lemma_peak_count_split(n, 0);
        } else {
            let k = lemma_largest_peak(n);
            lemma_frontier_peak_count(leaves, lo + k, hi);
        }
    }
}

// ---------------------------------------------------------------------------
// Exec helpers
// ---------------------------------------------------------------------------

/// `SHA-256(0x01 || left || right)` through the hashing capability.
fn hash_node<H: HashOracle>(hasher: &H, left: &Hash32, right: &Hash32) -> (out: Hash32)
    ensures
        out == spec_node_hash(*left, *right),
{
    let mut buf: Vec<u8> = Vec::with_capacity(1 + 2 * HASH_LEN);
    buf.push(1u8);
    buf.extend_from_slice(left.0.as_slice());
    buf.extend_from_slice(right.0.as_slice());
    proof {
        assert(buf@ =~= spec_node_preimage(*left, *right));
    }
    hasher.sha256(buf.as_slice())
}

pub(crate) fn hash_eq(a: &Hash32, b: &Hash32) -> (r: bool)
    ensures
        r == (*a == *b),
{
    let mut i: usize = 0;
    while i < HASH_LEN
        invariant
            i <= HASH_LEN,
            forall|j: int| 0 <= j < i ==> a.0[j] == b.0[j],
        decreases HASH_LEN - i,
    {
        if a.0[i] != b.0[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a.0 =~= b.0);
    }
    true
}

/// Largest power of two strictly less than `n` (`n >= 2`), without `u64` overflow.
fn lp2_u64(n: u64) -> (k: u64)
    requires
        n >= 2,
    ensures
        k as nat == spec_lp2(n as nat),
        0 < k < n,
{
    let mut k: u64 = 1;
    while k < n - k
        invariant
            spec_is_pow2(k as nat),
            0 < k < n,
        decreases n - k,
    {
        proof {
            lemma_pow2_double(k as nat);
        }
        k *= 2;
    }
    proof {
        lemma_lp2_unique(n as nat, k as nat);
    }
    k
}

/// Exec mirror of `spec_inclusion_root` over the first `plen` proof hashes.
fn inclusion_root_exec<H: HashOracle>(
    hasher: &H,
    index: u64,
    tree_size: u64,
    leaf_hash: Hash32,
    proof: &[Hash32],
    plen: usize,
) -> (out: Option<Hash32>)
    requires
        plen <= proof@.len(),
    ensures
        out == spec_inclusion_root(
            index as nat,
            tree_size as nat,
            leaf_hash,
            proof@.take(plen as int),
        ),
    decreases tree_size,
{
    if tree_size == 0 || index >= tree_size {
        return None;
    }
    if tree_size == 1 {
        return if plen == 0 {
            Some(leaf_hash)
        } else {
            None
        };
    }
    if plen == 0 {
        return None;
    }
    let k = lp2_u64(tree_size);
    let sibling = proof[plen - 1];
    proof {
        assert(proof@.take(plen as int).drop_last() =~= proof@.take(plen - 1));
    }
    if index < k {
        let left = inclusion_root_exec(hasher, index, k, leaf_hash, proof, plen - 1)?;
        Some(hash_node(hasher, &left, &sibling))
    } else {
        let right = inclusion_root_exec(
            hasher,
            index - k,
            tree_size - k,
            leaf_hash,
            proof,
            plen - 1,
        )?;
        Some(hash_node(hasher, &sibling, &right))
    }
}

/// Exec mirror of `spec_consistency_sub` over the first `plen` proof hashes.
fn consistency_sub_exec<H: HashOracle>(
    hasher: &H,
    old_size: u64,
    new_size: u64,
    is_complete_old: bool,
    known_old_root: Hash32,
    proof: &[Hash32],
    plen: usize,
) -> (out: Option<(Hash32, Hash32)>)
    requires
        plen <= proof@.len(),
    ensures
        out == spec_consistency_sub(
            old_size as nat,
            new_size as nat,
            is_complete_old,
            known_old_root,
            proof@.take(plen as int),
        ),
    decreases new_size,
{
    if old_size == 0 || old_size > new_size {
        return None;
    }
    if old_size == new_size {
        if is_complete_old {
            return if plen == 0 {
                Some((known_old_root, known_old_root))
            } else {
                None
            };
        }
        return if plen == 1 {
            Some((proof[0], proof[0]))
        } else {
            None
        };
    }
    if plen == 0 {
        return None;
    }
    let k = lp2_u64(new_size);
    let sibling = proof[plen - 1];
    proof {
        assert(proof@.take(plen as int).drop_last() =~= proof@.take(plen - 1));
    }
    if old_size <= k {
        let (o, l) = consistency_sub_exec(
            hasher,
            old_size,
            k,
            is_complete_old,
            known_old_root,
            proof,
            plen - 1,
        )?;
        Some((o, hash_node(hasher, &l, &sibling)))
    } else {
        let (o_r, r) = consistency_sub_exec(
            hasher,
            old_size - k,
            new_size - k,
            false,
            known_old_root,
            proof,
            plen - 1,
        )?;
        Some((hash_node(hasher, &sibling, &o_r), hash_node(hasher, &sibling, &r)))
    }
}

/// Folds canonical peaks right-to-left into the tree root.
pub(crate) fn fold_peaks<H: HashOracle>(hasher: &H, peaks: &[Hash32]) -> (root: Hash32)
    ensures
        root == spec_frontier_root(peaks@),
{
    if peaks.is_empty() {
        let empty: [u8; 0] = [];
        proof {
            assert(empty@ =~= Seq::empty());
        }
        return hasher.sha256(&empty);
    }
    let mut i: usize = peaks.len() - 1;
    let mut root = peaks[i];
    while i > 0
        invariant
            i < peaks@.len(),
            root == spec_frontier_root(peaks@.subrange(i as int, peaks@.len() as int)),
        decreases i,
    {
        i -= 1;
        root = hash_node(hasher, &peaks[i], &root);
        proof {
            let s = peaks@.subrange(i as int, peaks@.len() as int);
            assert(s.drop_first() =~= peaks@.subrange(i + 1, peaks@.len() as int));
            assert(s[0] == peaks@[i as int]);
        }
    }
    proof {
        assert(peaks@.subrange(0, peaks@.len() as int) =~= peaks@);
    }
    root
}

/// The frontier after appending `leaf_hash`, and its root.
///
/// Only the peak *count* is required, because that is all the indexing relies on. What the new
/// peaks mean depends on the old ones, so that part of the contract is conditional on the leaves.
///
/// Returns a new value rather than editing in place: `hasher` is foreign code, and if it panics
/// halfway through the merges the caller must not be left with half-merged peaks.
pub(crate) fn frontier_next<H: HashOracle>(
    hasher: &H,
    frontier: &Frontier,
    leaf_hash: Hash32,
) -> (res: Result<(Frontier, Hash32), AppendError>)
    requires
        frontier.hashes@.len() == spec_peak_count(frontier.tree_size as nat),
    ensures
        match res {
            Err(e) => e == AppendError::TreeSizeOverflow && frontier.tree_size == u64::MAX,
            Ok((next, root)) => {
                &&& next.tree_size == frontier.tree_size + 1
                &&& next.hashes@.len() == spec_peak_count(next.tree_size as nat)
                &&& root == spec_frontier_root(next.hashes@)
                &&& forall|leaves: Seq<Hash32>| #[trigger]
                    spec_frontier_tracks(*frontier, leaves) ==> {
                        &&& spec_frontier_tracks(next, leaves.push(leaf_hash))
                        &&& root == spec_root(leaves.push(leaf_hash))
                    }
            },
        },
{
    if frontier.tree_size == u64::MAX {
        return Err(AppendError::TreeSizeOverflow);
    }
    let ghost n = frontier.tree_size as nat;
    // Merge the pending subtree `h` (covering the last `c` leaves) with every equal-sized
    // trailing peak: one merge per trailing one-bit of the old tree size.
    let ghost mut c: nat = 1;
    let mut size = frontier.tree_size;
    let mut hashes = frontier.hashes.clone();
    let mut h = leaf_hash;
    proof {
        assert(size as nat * 1 == size as nat);
        assert(hashes@ =~= frontier.hashes@);
    }
    while size % 2 == 1
        invariant
            frontier.tree_size as nat == n,
            n < u64::MAX,
            hashes@.len() == spec_peak_count(size as nat),
            spec_peak_count(size as nat + 1) == spec_peak_count(n + 1),
            spec_is_pow2(c),
            size as nat * c + c == n + 1,
            forall|leaves: Seq<Hash32>| #[trigger]
                spec_frontier_tracks(*frontier, leaves) ==> {
                    &&& hashes@ == spec_frontier(leaves, 0, size as nat * c)
                    &&& h == spec_mth(leaves.push(leaf_hash), (n + 1 - c) as nat, n + 1)
                },
        decreases size,
    {
        let ghost covered = size as nat * c;
        proof {
            assert(covered >= c) by (nonlinear_arith)
                requires
                    covered == size as nat * c,
                    size >= 1,
            ;
            assert((size / 2) as nat * (2 * c) == size as nat * c - c) by (nonlinear_arith)
                requires
                    size % 2 == 1,
            ;
            lemma_pow2_double(c);
        }
        let last = hashes.len() - 1;
        let peak = hashes[last];
        hashes.truncate(last);
        h = hash_node(hasher, &peak, &h);
        proof {
            let lo = (covered - c) as nat;
            assert forall|leaves: Seq<Hash32>| #[trigger]
                spec_frontier_tracks(*frontier, leaves) implies {
                &&& hashes@ == spec_frontier(leaves, 0, lo)
                &&& h == spec_mth(leaves.push(leaf_hash), lo, n + 1)
            } by {
                let new_leaves = leaves.push(leaf_hash);
                lemma_frontier_last_peak(leaves, 0, covered, size as nat, c);
                assert(hashes@ =~= spec_frontier(leaves, 0, lo));
                lemma_mth_agree(leaves, new_leaves, lo, covered);
                lemma_mth_split(new_leaves, lo, c, n + 1);
            }
            c = 2 * c;
        }
        size /= 2;
    }
    hashes.push(h);
    let root = fold_peaks(hasher, hashes.as_slice());
    let next = Frontier { tree_size: frontier.tree_size + 1, hashes };
    proof {
        let s = (size + 1) as nat;
        assert(s * c == size as nat * c + c) by (nonlinear_arith)
            requires
                s == size + 1,
        ;
        assert forall|leaves: Seq<Hash32>| #[trigger]
            spec_frontier_tracks(*frontier, leaves) implies {
            &&& spec_frontier_tracks(next, leaves.push(leaf_hash))
            &&& root == spec_root(leaves.push(leaf_hash))
        } by {
            let new_leaves = leaves.push(leaf_hash);
            lemma_frontier_last_peak(new_leaves, 0, n + 1, s, c);
            lemma_frontier_agree(leaves, new_leaves, 0, (n + 1 - c) as nat);
            lemma_frontier_fold(new_leaves, 0, n + 1);
        }
    }
    Ok((next, root))
}

// ---------------------------------------------------------------------------
// Locked contract implementation
// ---------------------------------------------------------------------------

impl MerkleContract for VerifiedTlogCore {
    proof fn theorem_lp2_characterization(n: nat, other: nat) {
        lemma_lp2_props(n);
        if spec_is_pow2(other) && other < n && n <= 2 * other {
            lemma_lp2_unique(n, other);
        }
    }

    proof fn theorem_inclusion_completeness(leaf_hashes: Seq<Hash32>, index: nat) {
        lemma_inclusion_complete(leaf_hashes, 0, leaf_hashes.len(), index);
    }

    proof fn theorem_inclusion_soundness(
        leaf_hashes: Seq<Hash32>,
        index: nat,
        leaf_hash: Hash32,
        proof: Seq<Hash32>,
    ) {
        lemma_inclusion_sound(leaf_hashes, 0, leaf_hashes.len(), index, leaf_hash, proof);
    }

    proof fn theorem_consistency_completeness(leaf_hashes: Seq<Hash32>, old_size: nat) {
        let old_leaves = leaf_hashes.take(old_size as int);
        lemma_mth_agree(old_leaves, leaf_hashes, 0, old_size);
        lemma_consistency_complete(
            leaf_hashes,
            0,
            leaf_hashes.len(),
            old_size,
            true,
            spec_root(old_leaves),
        );
    }

    proof fn theorem_consistency_soundness(
        leaf_hashes: Seq<Hash32>,
        old_size: nat,
        old_root: Hash32,
        proof: Seq<Hash32>,
    ) {
        let old_leaves = leaf_hashes.take(old_size as int);
        lemma_mth_agree(old_leaves, leaf_hashes, 0, old_size);
        lemma_consistency_sound(
            leaf_hashes,
            0,
            leaf_hashes.len(),
            old_size,
            true,
            old_root,
            proof,
            old_root,
        );
    }

    proof fn theorem_frontier_fold_equals_root(leaf_hashes: Seq<Hash32>) {
        lemma_frontier_fold(leaf_hashes, 0, leaf_hashes.len());
        assert(spec_two_pow(64) == 0x1_0000_0000_0000_0000) by (compute_only);
        lemma_frontier_len(leaf_hashes, 0, leaf_hashes.len(), 64);
    }

    proof fn theorem_tile_entries_immutable_on_append(
        leaf_hashes: Seq<Hash32>,
        new_leaf: Hash32,
        level: nat,
        tile_index: nat,
        entry_idx: nat,
    ) {
        let span = spec_pow256(level);
        let lo = (tile_index * 256 + entry_idx) * span;
        lemma_mth_agree(leaf_hashes, leaf_hashes.push(new_leaf), lo, lo + span);
    }

    fn leaf_hash<H: HashOracle>(hasher: &H, entry: &[u8]) -> (out: Result<Hash32, AppendError>) {
        if entry.len() > MAX_ENTRY_BYTES {
            return Err(AppendError::EntryTooLarge);
        }
        let mut buf: Vec<u8> = Vec::with_capacity(1 + entry.len());
        buf.push(0u8);
        buf.extend_from_slice(entry);
        proof {
            assert(buf@ =~= spec_leaf_preimage(entry@));
        }
        Ok(hasher.sha256(buf.as_slice()))
    }

    fn verify_inclusion<H: HashOracle>(
        hasher: &H,
        index: u64,
        tree_size: u64,
        leaf_hash: Hash32,
        proof: &[Hash32],
        expected_root: Hash32,
    ) -> (res: Result<(), ProofError>) {
        proof {
            assert(proof@.take(proof@.len() as int) =~= proof@);
        }
        if tree_size == 0 {
            return Err(ProofError::EmptyTree);
        }
        if index >= tree_size {
            return Err(ProofError::IndexOutOfBounds);
        }
        match inclusion_root_exec(hasher, index, tree_size, leaf_hash, proof, proof.len()) {
            None => Err(ProofError::MalformedProofLength),
            Some(root) => {
                if hash_eq(&root, &expected_root) {
                    Ok(())
                } else {
                    Err(ProofError::RootMismatch)
                }
            },
        }
    }

    fn verify_consistency<H: HashOracle>(
        hasher: &H,
        old_size: u64,
        new_size: u64,
        old_root: Hash32,
        new_root: Hash32,
        proof: &[Hash32],
    ) -> (res: Result<(), ProofError>) {
        proof {
            assert(proof@.take(proof@.len() as int) =~= proof@);
        }
        if old_size == 0 {
            return Err(ProofError::EmptyTree);
        }
        if old_size > new_size {
            return Err(ProofError::InvalidRange);
        }
        match consistency_sub_exec(hasher, old_size, new_size, true, old_root, proof, proof.len()) {
            None => Err(ProofError::MalformedProofLength),
            Some((computed_old, computed_new)) => {
                if hash_eq(&computed_old, &old_root) && hash_eq(&computed_new, &new_root) {
                    Ok(())
                } else {
                    Err(ProofError::RootMismatch)
                }
            },
        }
    }

    fn frontier_append<H: HashOracle>(
        hasher: &H,
        frontier: &mut Frontier,
        leaf_hash: Hash32,
        Ghost(leaf_hashes): Ghost<Seq<Hash32>>,
    ) -> (res: Result<Hash32, AppendError>) {
        proof {
            lemma_frontier_peak_count(leaf_hashes, 0, leaf_hashes.len());
            assert(spec_frontier_tracks(*frontier, leaf_hashes));
        }
        let (next, root) = frontier_next(hasher, frontier, leaf_hash)?;
        *frontier = next;
        Ok(root)
    }
}

} // verus!

#[cfg(test)]
pub(crate) mod tests {
    //! Stock-Rust differential tests of the exec paths against an independent RFC 9162
    //! reference written directly from the recursive definitions (`MTH`, `PATH`, `SUBPROOF`).
    //! The hasher is a deterministic non-cryptographic stand-in: only tree structure is tested.

    use super::*;

    pub(crate) struct ToyHasher;

    impl HashOracle for ToyHasher {
        fn sha256(&self, data: &[u8]) -> Hash32 {
            let mut state: [u64; 4] = [
                0x6a09_e667_f3bc_c908,
                0xbb67_ae85_84ca_a73b,
                0x3c6e_f372_fe94_f82b,
                0xa54f_f53a_5f1d_36f1,
            ];
            for (i, byte) in data.iter().enumerate() {
                let j = i % 4;
                let mixed = (state[j] ^ u64::from(*byte)).wrapping_mul(0x0000_0100_0000_01b3);
                state[j] = mixed.rotate_left(23) ^ state[(j + 1) % 4];
            }
            let mut out = [0u8; 32];
            for round in 0..4 {
                let len = data.len() as u64;
                state[round] = (state[round] ^ len).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                state[round] ^= state[round] >> 29;
                out[round * 8..(round + 1) * 8].copy_from_slice(&state[round].to_be_bytes());
            }
            Hash32(out)
        }
    }

    verus! {

    fn no_ghost_leaves() -> Ghost<Seq<Hash32>> {
        Ghost(Seq::empty())
    }

    } // verus!

    pub(crate) fn leaf(i: usize) -> Hash32 {
        let entry = (i as u64).to_be_bytes();
        VerifiedTlogCore::leaf_hash(&ToyHasher, &entry).expect("small entry")
    }

    pub(crate) fn leaves(n: usize) -> Vec<Hash32> {
        (0..n).map(leaf).collect()
    }

    pub(crate) fn node(left: &Hash32, right: &Hash32) -> Hash32 {
        let mut buf = vec![1u8];
        buf.extend_from_slice(&left.0);
        buf.extend_from_slice(&right.0);
        ToyHasher.sha256(&buf)
    }

    fn split(n: usize) -> usize {
        let mut k = 1;
        while k * 2 < n {
            k *= 2;
        }
        k
    }

    pub(crate) fn mth(d: &[Hash32]) -> Hash32 {
        match d.len() {
            0 => ToyHasher.sha256(&[]),
            1 => d[0],
            n => {
                let k = split(n);
                node(&mth(&d[..k]), &mth(&d[k..]))
            }
        }
    }

    fn path(d: &[Hash32], m: usize) -> Vec<Hash32> {
        if d.len() <= 1 {
            return Vec::new();
        }
        let k = split(d.len());
        if m < k {
            let mut p = path(&d[..k], m);
            p.push(mth(&d[k..]));
            p
        } else {
            let mut p = path(&d[k..], m - k);
            p.push(mth(&d[..k]));
            p
        }
    }

    fn subproof(d: &[Hash32], m: usize, complete: bool) -> Vec<Hash32> {
        if m == d.len() {
            return if complete { Vec::new() } else { vec![mth(d)] };
        }
        let k = split(d.len());
        if m <= k {
            let mut p = subproof(&d[..k], m, complete);
            p.push(mth(&d[k..]));
            p
        } else {
            let mut p = subproof(&d[k..], m - k, false);
            p.push(mth(&d[..k]));
            p
        }
    }

    #[test]
    fn leaf_hash_prefixes_zero_and_enforces_entry_bound() {
        let entry = b"hello tiles";
        let mut preimage = vec![0u8];
        preimage.extend_from_slice(entry);
        assert_eq!(
            VerifiedTlogCore::leaf_hash(&ToyHasher, entry),
            Ok(ToyHasher.sha256(&preimage))
        );
        let max = vec![7u8; MAX_ENTRY_BYTES];
        assert!(VerifiedTlogCore::leaf_hash(&ToyHasher, &max).is_ok());
        let too_big = vec![7u8; MAX_ENTRY_BYTES + 1];
        assert_eq!(
            VerifiedTlogCore::leaf_hash(&ToyHasher, &too_big),
            Err(AppendError::EntryTooLarge)
        );
    }

    #[test]
    fn inclusion_accepts_reference_paths_and_rejects_tampering() {
        for n in 1..=35usize {
            let d = leaves(n);
            let root = mth(&d);
            for m in 0..n {
                let proof = path(&d, m);
                let verify = |index: usize, size: usize, lh: Hash32, p: &[Hash32]| {
                    VerifiedTlogCore::verify_inclusion(
                        &ToyHasher,
                        index as u64,
                        size as u64,
                        lh,
                        p,
                        root,
                    )
                };
                assert_eq!(verify(m, n, d[m], &proof), Ok(()), "n={n} m={m}");
                assert_eq!(
                    verify(m, n, leaf(n + 1), &proof),
                    Err(ProofError::RootMismatch),
                    "wrong leaf n={n} m={m}"
                );
                assert_eq!(
                    verify(n, n, d[m], &proof),
                    Err(ProofError::IndexOutOfBounds)
                );
                let mut longer = proof.clone();
                longer.push(leaf(99));
                assert!(verify(m, n, d[m], &longer).is_err(), "extended n={n} m={m}");
                if !proof.is_empty() {
                    assert!(
                        verify(m, n, d[m], &proof[..proof.len() - 1]).is_err(),
                        "truncated n={n} m={m}"
                    );
                    let other = if m == 0 { 1 } else { m - 1 };
                    assert!(verify(other, n, d[m], &proof).is_err(), "moved n={n} m={m}");
                }
            }
        }
        assert_eq!(
            VerifiedTlogCore::verify_inclusion(&ToyHasher, 0, 0, leaf(0), &[], mth(&[])),
            Err(ProofError::EmptyTree)
        );
    }

    #[test]
    fn consistency_accepts_reference_subproofs_and_rejects_tampering() {
        for n in 1..=35usize {
            let d = leaves(n);
            let new_root = mth(&d);
            for m in 1..=n {
                let old_root = mth(&d[..m]);
                let proof = subproof(&d, m, true);
                let verify = |old: usize, new: usize, or: Hash32, nr: Hash32, p: &[Hash32]| {
                    VerifiedTlogCore::verify_consistency(
                        &ToyHasher, old as u64, new as u64, or, nr, p,
                    )
                };
                assert_eq!(
                    verify(m, n, old_root, new_root, &proof),
                    Ok(()),
                    "n={n} m={m}"
                );
                assert!(
                    verify(m, n, leaf(77), new_root, &proof).is_err(),
                    "wrong old root n={n} m={m}"
                );
                assert!(
                    verify(m, n, old_root, leaf(78), &proof).is_err(),
                    "wrong new root n={n} m={m}"
                );
                let mut longer = proof.clone();
                longer.push(leaf(99));
                assert!(
                    verify(m, n, old_root, new_root, &longer).is_err(),
                    "extended n={n} m={m}"
                );
                if !proof.is_empty() {
                    assert!(
                        verify(m, n, old_root, new_root, &proof[..proof.len() - 1]).is_err(),
                        "truncated n={n} m={m}"
                    );
                }
                assert_eq!(
                    verify(0, n, old_root, new_root, &proof),
                    Err(ProofError::EmptyTree)
                );
                assert_eq!(
                    verify(n + 1, n, old_root, new_root, &proof),
                    Err(ProofError::InvalidRange)
                );
            }
        }
    }

    #[test]
    fn frontier_append_tracks_reference_root_and_peaks() {
        let mut frontier = Frontier {
            tree_size: 0,
            hashes: Vec::new(),
        };
        let mut d: Vec<Hash32> = Vec::new();
        for i in 0..200usize {
            let lh = leaf(i);
            d.push(lh);
            let root =
                VerifiedTlogCore::frontier_append(&ToyHasher, &mut frontier, lh, no_ghost_leaves());
            assert_eq!(root, Ok(mth(&d)), "size={}", i + 1);
            assert_eq!(frontier.tree_size, (i + 1) as u64);
            assert_eq!(frontier.hashes.len(), (i + 1).count_ones() as usize);
            // Peaks are the complete subtrees named by the set bits of the size, largest first.
            let mut lo = 0usize;
            let mut peaks = Vec::new();
            for bit in (0..usize::BITS).rev() {
                let width = 1usize << bit;
                if (i + 1) & width != 0 {
                    peaks.push(mth(&d[lo..lo + width]));
                    lo += width;
                }
            }
            assert_eq!(frontier.hashes, peaks, "size={}", i + 1);
        }
    }

    #[test]
    fn frontier_append_refuses_u64_overflow_without_mutation() {
        let mut frontier = Frontier {
            tree_size: u64::MAX,
            hashes: vec![leaf(1), leaf(2)],
        };
        let before = frontier.clone();
        assert_eq!(
            VerifiedTlogCore::frontier_append(
                &ToyHasher,
                &mut frontier,
                leaf(3),
                no_ghost_leaves()
            ),
            Err(AppendError::TreeSizeOverflow)
        );
        assert_eq!(frontier, before);
    }
}
