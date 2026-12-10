# Engineering Principles (Reified Into Code, Compiler, and Oracle)

Principles live in compiler rules, Verus contracts, DST harnesses, and OS boundaries—never prose alone.

1. **Pre-VT-x / Popek–Goldberg & Three-Layer Ontology:** Separate (1) **Verified Core** (pure sans-IO Rust + Verus), (2) **Control Protocol / Wire Boundary**, and (3) **Trusted Edge / Userspace Surfaces**.
2. **OSTEP + Object-Capability Security + Lambda Calculus:** Zero ambient authority in proven crates (`clippy.toml` bans system clocks, `HashMap`/`HashSet`, threads, `async`, filesystem, env, and network I/O). Core transitions are pure reductions: `step(state, input) -> Result<deltas, Rejection>`.
3. **Brooker I & II (Safety + Liveness + Seam Honesty):**
   - Zero `assume`, `admit`, `assume_specification`, or `unsafe` in proven crates.
   - Every Verus proof suite pairs with a **failing non-vacuity witness** (`--features non_vacuity_witness`) and **mutation foils** killed by Verus or blind tests.
   - Treat the pure-core ↔ I/O-edge seam as the primary bug surface (Cook): enforce liveness, crash recovery, torn writes, and cancellation via seeded DST and real `SIGKILL` tests.
   - Maintain [`VERIFICATION.md`](VERIFICATION.md) ("What is not covered?") and [`LOG.md`](LOG.md) honestly.
4. **Joshi DST:** Single-threaded `tick` loop, `SimDisk` (torn writes, bitrot, crash between any two writes, `fsync` failure), `SimClock`, and explicit `SeededRng` so any failure replays bit-for-bit by seed.
5. **Sridharan (`copyconstruct`) Perf Discipline:** Gate optimizations with paired baseline-vs-candidate micro-benchmarks and open-loop bursty workloads (MMPP-2), judged by exact Wilcoxon signed-rank on per-round log-ratios—never single-run averages.
6. **Zero-Verus Forkability:** `cargo test --workspace` compiles and passes on stock stable Rust (`vstd` erases `verus!` ghost/proof code cleanly without any Verus installation), while `scripts/check.sh` runs `cargo-verus verify` + exact-1-error non-vacuity sentinel.
