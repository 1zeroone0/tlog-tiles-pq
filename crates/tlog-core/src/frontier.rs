//! [`VerifiedFrontier`]: a Merkle frontier that ordinary Rust cannot misuse.
//!
//! [`MerkleContract::frontier_append`] requires the caller to prove that the peaks belong to a
//! known leaf sequence. Verus enforces that; stock Rust erases it. No executable function here has a
//! `requires`. The erased condition is split into the two facts it bundled:
//!
//! - The peak *count* is what keeps the code from panicking. It is a private type invariant,
//!   checked at run time when peaks come back from disk.
//! - The peak *values* are what make the roots right. No code can check them without the leaves,
//!   so [`VerifiedFrontier::resume`] compares their fold with a trusted root, and
//!   `theorem_frontier_peaks_sound` says why that is enough.

use crate::contract::*;
use crate::merkle::*;
use crate::spec::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Why comparing one root is enough
// ---------------------------------------------------------------------------

/// Finite set of interior-node preimages hashed while folding `peaks` into a root.
pub open spec fn spec_fold_preimages(peaks: Seq<Hash32>) -> Set<Seq<u8>>
    decreases peaks.len(),
{
    if peaks.len() <= 1 {
        Set::empty()
    } else {
        let rest = peaks.drop_first();
        spec_fold_preimages(rest).insert(spec_node_preimage(peaks[0], spec_frontier_root(rest)))
    }
}

/// Soundness: if the stored peaks fold to the signed root, they are the right peaks, or you have
/// found a SHA-256 collision.
///
/// The collision is between a node hashed while folding `peaks` and a node of the real tree. Both
/// sets are finite and fixed by the inputs: "some collision exists" alone would be vacuously true.
pub proof fn theorem_frontier_peaks_sound(leaves: Seq<Hash32>, peaks: Seq<Hash32>)
    requires
        peaks.len() == spec_peak_count(leaves.len()),
        spec_frontier_root(peaks) == spec_root(leaves),
    ensures
        peaks == spec_frontier(leaves, 0, leaves.len()) || spec_collision_between(
            spec_fold_preimages(peaks),
            spec_tree_preimages(leaves, 0, leaves.len()),
        ),
{
    lemma_peaks_sound(leaves, 0, leaves.len(), peaks);
}

/// Completeness: the right peaks always have the right count and fold to the signed root.
pub proof fn theorem_frontier_peaks_complete(leaves: Seq<Hash32>)
    ensures
        spec_frontier(leaves, 0, leaves.len()).len() == spec_peak_count(leaves.len()),
        spec_frontier_root(spec_frontier(leaves, 0, leaves.len())) == spec_root(leaves),
{
    lemma_frontier_peak_count(leaves, 0, leaves.len());
    lemma_frontier_fold(leaves, 0, leaves.len());
}

/// Peel the largest peak: both sides are `node(first, rest)` with equal hashes, so either the two
/// preimages differ (a collision) or they are equal and the claim recurses into `rest`.
proof fn lemma_peaks_sound(leaves: Seq<Hash32>, lo: nat, hi: nat, peaks: Seq<Hash32>)
    requires
        lo <= hi <= leaves.len(),
        peaks.len() == spec_peak_count((hi - lo) as nat),
        spec_frontier_root(peaks) == spec_mth(leaves, lo, hi),
    ensures
        peaks == spec_frontier(leaves, lo, hi) || spec_collision_between(
            spec_fold_preimages(peaks),
            spec_tree_preimages(leaves, lo, hi),
        ),
    decreases hi - lo,
{
    let n = (hi - lo) as nat;
    if n == 0 {
        assert(peaks =~= spec_frontier(leaves, lo, hi));
    } else if spec_is_pow2(n) {
        lemma_peak_count_split(n, 0);
        assert(peaks =~= spec_frontier(leaves, lo, hi));
    } else {
        let k = lemma_largest_peak(n);
        let rest = peaks.drop_first();
        let left = spec_mth(leaves, lo, lo + k);
        let right = spec_mth(leaves, lo + k, hi);
        let mine = spec_node_preimage(peaks[0], spec_frontier_root(rest));
        let theirs = spec_node_preimage(left, right);
        assert(spec_fold_preimages(peaks).contains(mine));
        assert(spec_tree_preimages(leaves, lo, hi).contains(theirs));
        if mine == theirs {
            lemma_node_preimage_injective(peaks[0], spec_frontier_root(rest), left, right);
            lemma_peaks_sound(leaves, lo + k, hi, rest);
            if rest == spec_frontier(leaves, lo + k, hi) {
                assert(peaks =~= seq![left] + rest);
            } else {
                lemma_collision_mono(
                    spec_fold_preimages(rest),
                    spec_tree_preimages(leaves, lo + k, hi),
                    spec_fold_preimages(peaks),
                    spec_tree_preimages(leaves, lo, hi),
                );
            }
        } else {
            assert(spec_sha256(mine) == spec_sha256(theirs));
        }
    }
}

// ---------------------------------------------------------------------------
// The type
// ---------------------------------------------------------------------------

/// `u64::count_ones`, which has no Verus specification.
fn peak_count(n: u64) -> (count: u64)
    ensures
        count as nat == spec_peak_count(n as nat),
        count <= n,
    decreases n,
{
    if n == 0 {
        0
    } else {
        n % 2 + peak_count(n / 2)
    }
}

/// A [`Frontier`] whose peak count always fits its size.
///
/// No method panics unless the hasher does, and then the frontier is unchanged. Guarantees about
/// roots are stated for the leaves the frontier `tracks`: [`empty`](Self::empty)
/// and [`resume`](Self::resume) establish them, and [`append`](Self::append) preserves them.
#[derive(Debug, PartialEq, Eq)]
pub struct VerifiedFrontier {
    inner: Frontier,
}

impl View for VerifiedFrontier {
    type V = Frontier;

    closed spec fn view(&self) -> Frontier {
        self.inner
    }
}

impl VerifiedFrontier {
    #[verifier::type_invariant]
    spec fn peak_count_fits(self) -> bool {
        self.inner.hashes@.len() == spec_peak_count(self.inner.tree_size as nat)
    }

    /// This is the canonical frontier of exactly these leaves.
    pub open spec fn tracks(self, leaves: Seq<Hash32>) -> bool {
        spec_frontier_tracks(self@, leaves)
    }

    /// The frontier of the empty tree.
    pub fn empty() -> (out: Self)
        ensures
            out.tracks(Seq::empty()),
    {
        VerifiedFrontier { inner: Frontier { tree_size: 0, hashes: Vec::new() } }
    }

    /// Rebuilds a frontier from untrusted `peaks` (largest first) and a trusted size and root.
    ///
    /// `Some` means the peaks are the right ones for every `tree_size`-leaf tree with this root,
    /// barring a SHA-256 collision. `None` means their count is wrong for `tree_size` or they do not
    /// fold to `root`.
    ///
    /// Take `tree_size` and `root` from the same checkpoint. A Merkle root does not commit to its
    /// tree size, so a wrong size with the same peak count is not detected here.
    pub fn resume<H: HashOracle>(
        hasher: &H,
        tree_size: u64,
        peaks: Vec<Hash32>,
        root: Hash32,
    ) -> (out: Option<Self>)
        ensures
            out.is_some() <==> {
                &&& peaks@.len() == spec_peak_count(tree_size as nat)
                &&& spec_frontier_root(peaks@) == root
            },
            out matches Some(f) ==> {
                &&& f@.tree_size == tree_size
                &&& f@.hashes@ == peaks@
                &&& forall|leaves: Seq<Hash32>|
                    leaves.len() == tree_size && #[trigger] spec_root(leaves) == root ==> {
                        f.tracks(leaves) || spec_collision_between(
                            spec_fold_preimages(peaks@),
                            spec_tree_preimages(leaves, 0, leaves.len()),
                        )
                    }
            },
    {
        if peaks.len() as u64 != peak_count(tree_size) {
            return None;
        }
        let frontier = VerifiedFrontier { inner: Frontier { tree_size, hashes: peaks } };
        if !hash_eq(&frontier.root(hasher), &root) {
            return None;
        }
        proof {
            assert forall|leaves: Seq<Hash32>|
                leaves.len() == tree_size && #[trigger] spec_root(leaves) == root implies {
                frontier.tracks(leaves) || spec_collision_between(
                    spec_fold_preimages(peaks@),
                    spec_tree_preimages(leaves, 0, leaves.len()),
                )
            } by {
                theorem_frontier_peaks_sound(leaves, peaks@);
            }
        }
        Some(frontier)
    }

    /// Appends one leaf hash and returns the new root. At `u64::MAX` leaves nothing changes.
    pub fn append<H: HashOracle>(&mut self, hasher: &H, leaf_hash: Hash32) -> (out: Result<
        Hash32,
        AppendError,
    >)
        ensures
            old(self)@.tree_size == u64::MAX ==> {
                &&& out == Err(AppendError::TreeSizeOverflow)
                &&& *final(self) == *old(self)
            },
            old(self)@.tree_size < u64::MAX ==> {
                &&& out == Ok(spec_frontier_root(final(self)@.hashes@))
                &&& final(self)@.tree_size == old(self)@.tree_size + 1
                &&& forall|leaves: Seq<Hash32>| #[trigger]
                    old(self).tracks(leaves) ==> {
                        &&& final(self).tracks(leaves.push(leaf_hash))
                        &&& out == Ok(spec_root(leaves.push(leaf_hash)))
                    }
            },
    {
        proof {
            use_type_invariant(&*self);
        }
        let (next, root) = frontier_next(hasher, &self.inner, leaf_hash)?;
        *self = VerifiedFrontier { inner: next };
        Ok(root)
    }

    pub fn tree_size(&self) -> (out: u64)
        ensures
            out == self@.tree_size,
    {
        self.inner.tree_size
    }

    /// Current tree root (`SHA-256("")` for the empty tree).
    pub fn root<H: HashOracle>(&self, hasher: &H) -> (out: Hash32)
        ensures
            out == spec_frontier_root(self@.hashes@),
            forall|leaves: Seq<Hash32>| #[trigger] self.tracks(leaves) ==> out == spec_root(leaves),
    {
        proof {
            assert forall|leaves: Seq<Hash32>| #[trigger]
                self.tracks(leaves) implies spec_frontier_root(self@.hashes@) == spec_root(
                leaves,
            ) by {
                theorem_frontier_peaks_complete(leaves);
            }
        }
        fold_peaks(hasher, self.inner.hashes.as_slice())
    }

    /// Read-only size and peaks, e.g. for writing to disk.
    pub fn as_frontier(&self) -> (out: &Frontier)
        ensures
            *out == self@,
            out.hashes@.len() == spec_peak_count(out.tree_size as nat),
    {
        proof {
            use_type_invariant(self);
        }
        &self.inner
    }
}

impl Clone for VerifiedFrontier {
    fn clone(&self) -> (out: Self)
        ensures
            out@.tree_size == self@.tree_size,
            out@.hashes@ == self@.hashes@,
    {
        proof {
            use_type_invariant(self);
        }
        let hashes = self.inner.hashes.clone();
        assert(hashes@ =~= self.inner.hashes@);
        VerifiedFrontier { inner: Frontier { tree_size: self.inner.tree_size, hashes } }
    }
}

} // verus!

#[cfg(test)]
mod tests {
    //! Stock-Rust tests against the independent recursive reference in `merkle::tests`.

    use super::*;
    use crate::merkle::tests::{leaf, leaves, mth, node, ToyHasher};
    use std::cell::Cell;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    /// Reference peaks: the complete subtrees named by the one-bits of the size, largest first.
    fn peaks(d: &[Hash32]) -> Vec<Hash32> {
        let mut lo = 0;
        let mut out = Vec::new();
        for bit in (0..usize::BITS).rev() {
            let width = 1usize << bit;
            if d.len() & width != 0 {
                out.push(mth(&d[lo..lo + width]));
                lo += width;
            }
        }
        out
    }

    fn fold(peaks: &[Hash32]) -> Hash32 {
        let (last, rest) = peaks.split_last().expect("nonempty");
        rest.iter().rev().fold(*last, |acc, peak| node(peak, &acc))
    }

    fn resume(size: usize, peaks: &[Hash32], root: Hash32) -> Option<VerifiedFrontier> {
        VerifiedFrontier::resume(&ToyHasher, size as u64, peaks.to_vec(), root)
    }

    #[test]
    fn resume_refuses_bad_peaks_and_roots() {
        for n in 1..=130usize {
            let d = leaves(n);
            let (good, root) = (peaks(&d), mth(&d));
            assert!(resume(n, &good, root).is_some(), "n={n}");
            assert!(resume(n, &good, leaf(999)).is_none(), "wrong root n={n}");
            for i in 0..good.len() {
                let mut missing = good.clone();
                missing.remove(i);
                assert!(resume(n, &missing, root).is_none(), "missing {i} n={n}");

                let mut extra = good.clone();
                extra.insert(i, good[i]);
                assert!(resume(n, &extra, root).is_none(), "extra {i} n={n}");

                let mut altered = good.clone();
                altered[i].0[31] ^= 1;
                assert!(resume(n, &altered, root).is_none(), "altered {i} n={n}");

                if i > 0 {
                    let mut reordered = good.clone();
                    reordered.swap(i - 1, i);
                    assert!(resume(n, &reordered, root).is_none(), "swapped {i} n={n}");
                }
            }
        }
    }

    /// These lists do fold to the right root, so only the count check can refuse them.
    #[test]
    fn resume_refuses_wrong_count_even_when_the_fold_matches() {
        for n in 2..=130usize {
            let d = leaves(n);
            let root = mth(&d);
            if n.is_power_of_two() {
                let halves = [mth(&d[..n / 2]), mth(&d[n / 2..])];
                assert_eq!(fold(&halves), root);
                assert!(resume(n, &halves, root).is_none(), "too many n={n}");
            } else {
                assert!(resume(n, &[root], root).is_none(), "too few n={n}");
            }
        }
    }

    #[test]
    fn resume_then_append_matches_reference_for_sizes_0_through_300() {
        let d = leaves(301);
        let mut grown = VerifiedFrontier::empty();
        for n in 0..=300usize {
            let mut resumed = resume(n, &peaks(&d[..n]), mth(&d[..n])).expect("honest peaks");
            assert_eq!(resumed, grown, "n={n}");
            assert_eq!(resumed.tree_size(), n as u64);
            assert_eq!(resumed.root(&ToyHasher), mth(&d[..n]), "n={n}");

            let next = mth(&d[..=n]);
            assert_eq!(resumed.append(&ToyHasher, d[n]), Ok(next), "n={n}");
            assert_eq!(grown.append(&ToyHasher, d[n]), Ok(next), "n={n}");
            assert_eq!(resumed.root(&ToyHasher), next, "n={n}");
            assert_eq!(resumed.as_frontier().tree_size, n as u64 + 1);
            assert_eq!(resumed.as_frontier().hashes, peaks(&d[..=n]), "n={n}");
        }
    }

    #[test]
    fn size_zero_round_trip() {
        let empty_root = mth(&[]);
        assert_eq!(VerifiedFrontier::empty().root(&ToyHasher), empty_root);
        assert_eq!(resume(0, &[], empty_root), Some(VerifiedFrontier::empty()));
        assert_eq!(resume(0, &[], leaf(0)), None);
        assert_eq!(resume(0, &[empty_root], empty_root), None);
        assert_eq!(resume(1, &[], empty_root), None);
    }

    /// No real tree has these peaks, so this also covers a frontier that tracks nothing.
    #[test]
    fn append_reaches_u64_max_then_refuses_without_mutation() {
        let made_up = leaves(63);
        let mut frontier =
            VerifiedFrontier::resume(&ToyHasher, u64::MAX - 1, made_up.clone(), fold(&made_up))
                .expect("63 peaks that fold to the given root");
        let all = leaves(64);
        assert_eq!(frontier.append(&ToyHasher, all[63]), Ok(fold(&all)));
        assert_eq!(frontier.tree_size(), u64::MAX);

        let before = frontier.clone();
        assert_eq!(
            frontier.append(&ToyHasher, leaf(64)),
            Err(AppendError::TreeSizeOverflow)
        );
        assert_eq!(frontier, before);
        assert_eq!(frontier.as_frontier().hashes, all);
    }

    #[test]
    fn append_is_atomic_when_the_hasher_panics() {
        struct PanicsAfter(Cell<u32>);
        impl HashOracle for PanicsAfter {
            fn sha256(&self, data: &[u8]) -> Hash32 {
                let left = self.0.get().checked_sub(1).expect("hasher gave up");
                self.0.set(left);
                ToyHasher.sha256(data)
            }
        }

        // 55 = 0b110111: three merges, then two hashes to fold the three remaining peaks.
        let d = leaves(55);
        let mut frontier = resume(55, &peaks(&d), mth(&d)).expect("honest peaks");
        let before = frontier.clone();
        for allowed in 0..5 {
            let hasher = PanicsAfter(Cell::new(allowed));
            let attempt = catch_unwind(AssertUnwindSafe(|| frontier.append(&hasher, leaf(55))));
            assert!(attempt.is_err(), "allowed={allowed}");
            assert_eq!(frontier, before, "allowed={allowed}");
        }
        assert_eq!(frontier.append(&ToyHasher, leaf(55)), Ok(mth(&leaves(56))));
    }
}
