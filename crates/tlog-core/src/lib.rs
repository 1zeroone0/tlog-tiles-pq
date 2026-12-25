//! `tlog-core`: Pure sans-IO Verus-verified C2SP `tlog-tiles` + ML-DSA-44 core.
//!
//! Boundary discipline:
//! - [`spec`]: Locked mathematical specification (C2SP / RFC 9162 / FIPS 204 wire rules).
//! - [`contract`]: Locked external-behavior traits (`T1..T10`), public types, and error enums.
//!
//! Compiles on stock stable Rust (ghost/proof code erased) and verifies under `cargo-verus`.
//! Implementation modules live beside these locked files and may not alter them.

pub mod contract;
pub mod frontier;
pub mod merkle;
pub mod policy_witness;
pub mod spec;
pub mod tile_bundle;

use vstd::prelude::*;

verus! {

/// The Verus-verified implementation of the locked `tlog-core` contracts.
///
/// Zero-sized and stateless: every operation is an associated function that takes its
/// capabilities (hashing, signature verification) explicitly.
pub struct VerifiedTlogCore;

} // verus!

/// Compile-time proof that [`VerifiedTlogCore`] implements every locked contract it claims.
const _: fn() = || {
    fn implements_locked_contracts<
        T: contract::MerkleContract
            + contract::TileAndBundleContract
            + contract::PolicyAndWitnessContract,
    >() {
    }
    implements_locked_contracts::<VerifiedTlogCore>();
};

#[cfg(feature = "non_vacuity_witness")]
mod non_vacuity {
    use crate::spec::*;
    use vstd::prelude::*;

    verus! {
        /// Proves all locked spec primitives are satisfiable and Verus checks assertions.
        /// `scripts/check.sh` requires `--features non_vacuity_witness` to fail with EXACTLY 1 error at
        /// the `NON_VACUITY_SENTINEL` line below (so an earlier assertion failure can never fake a pass).
        pub proof fn non_vacuity_witness_spec_is_satisfiable(
            h0: Hash32,
            h1: Hash32,
            h2: Hash32,
            h3: Hash32,
            h4: Hash32,
            h5: Hash32,
            h6: Hash32,
        ) {
            // 1. Inclusion + consistency at size 3 (explicit fuel so every assert passes).
            let leaves3 = seq![h0, h1, h2];
            reveal_with_fuel(spec_lp2, 4);
            reveal_with_fuel(spec_mth, 4);
            reveal_with_fuel(spec_inclusion_root, 4);
            reveal_with_fuel(spec_consistency_sub, 4);
            assert(spec_lp2(3) == 2);
            assert(spec_lp2(2) == 1);
            let root3 = spec_root(leaves3);
            let root2 = spec_node_hash(h0, h1);
            assert(root3 == spec_node_hash(root2, h2));
            assert(spec_inclusion_root(0, 3, h0, seq![h1, h2]) == Some(root3));
            assert(spec_consistency_valid(2, 3, root2, root3, seq![h2]));

            // 2. Frontier at size 7 (the exact boundary where left vs. right fold diverges).
            let leaves7 = seq![h0, h1, h2, h3, h4, h5, h6];
            reveal_with_fuel(spec_is_pow2, 5);
            reveal_with_fuel(spec_lp2, 5);
            reveal_with_fuel(spec_mth, 6);
            reveal_with_fuel(spec_frontier, 5);
            reveal_with_fuel(spec_frontier_root, 5);
            let p4 = spec_mth(leaves7, 0, 4);
            let p2 = spec_mth(leaves7, 4, 6);
            let p1 = h6;
            assert(spec_frontier(leaves7, 0, 7) =~= seq![p4, p2, p1]);
            assert(spec_frontier_root(seq![p4, p2, p1]) == spec_node_hash(p4, spec_node_hash(p2, p1)));
            assert(spec_frontier_root(spec_frontier(leaves7, 0, 7)) == spec_root(leaves7));

            // 3. C2SP s = 256 partial-tile boundary.
            reveal_with_fuel(spec_pow256, 3);
            assert(spec_pow256(0) == 1);
            assert(spec_pow256(1) == 256);
            assert(spec_tile_width(256, 0) == 0);
            assert(spec_tile_count(256, 0) == 1);
            assert(spec_tile_width(256, 1) == 1);

            // 4. Entry bundle encoding satisfiability.
            reveal_with_fuel(spec_encode_entry_bundle, 3);
            assert(spec_encode_entry_bundle(seq![seq![0x41u8, 0x42u8]]) =~= seq![0u8, 2u8, 0x41u8, 0x42u8]);

            // NON_VACUITY_SENTINEL: `scripts/check.sh` checks for 1 error at this exact line.
            assert(false);
        }
    }
}
