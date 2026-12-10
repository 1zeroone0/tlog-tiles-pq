#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

export CARGO_HOME="${CARGO_HOME:-/Users/engineer/rr/bon-cargo-home}"
OFFLINE_FLAG="--offline"
VERUS_BIN="/opt/bon/verus"

# Locked contract SHA-256 pins (owner-approved M0 envelope; agents may NOT edit these files).
SPEC_SHA256="bdaf913211b358efc3489bf7bb1de8c9a17888ba4a2a41dc97268aca6e6d5801"
CONTRACT_SHA256="1780b658adffc0e5b91174dc0319b2f4c27eec77ab18dd8ebc34008d07d9e53a"

sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    sha256sum "$1" | awk '{print $1}'
  fi
}

echo "==> [0/5] Locked contract SHA-256 integrity check"
if [[ "$(sha256_file crates/tlog-core/src/spec.rs)" != "$SPEC_SHA256" ]]; then
  echo "ERROR: locked crates/tlog-core/src/spec.rs was modified!" >&2
  exit 1
fi
if [[ "$(sha256_file crates/tlog-core/src/contract.rs)" != "$CONTRACT_SHA256" ]]; then
  echo "ERROR: locked crates/tlog-core/src/contract.rs was modified!" >&2
  exit 1
fi

echo "==> [1/5] Hardened banned-construct & escape-hatch scan"
# Scan fails closed if grep hits an I/O error (exit 2) OR finds any banned pattern (exit 0).
scan_forbidden() {
  local pattern="$1"
  local target="$2"
  local label="$3"
  local out
  set +e
  out="$(grep -rnE "$pattern" "$target" 2>&1)"
  local rc=$?
  set -e
  if [[ $rc -eq 0 ]]; then
    echo "ERROR: forbidden $label found in $target:" >&2
    echo "$out" >&2
    exit 1
  elif [[ $rc -ne 1 ]]; then
    echo "ERROR: grep failed (rc=$rc) scanning $target: $out" >&2
    exit 1
  fi
}

scan_forbidden '\b(assume|admit|assume_specification)\b|assume_|axiom[[:space:]]+fn|verifier::external|external_body|exec_allows_no_decreases_clause|\bunsafe\b|cfg\([[:space:]]*verus_keep_ghost|#\[path|include!' crates/tlog-core/src "verification/soundness escape hatch"
scan_forbidden '\[patch' Cargo.toml "vstd/dependency patch override"
if find crates/tlog-core -name 'build.rs' | grep -q .; then
  echo "ERROR: build.rs is forbidden in tlog-core!" >&2
  exit 1
fi

echo "==> [2/5] cargo fmt --check"
cargo fmt --all -- --check

echo "==> [3/5] cargo clippy --workspace --all-targets -- -D warnings"
cargo clippy --workspace --all-targets $OFFLINE_FLAG -- -D warnings

echo "==> [4/5] Stock cargo test --workspace (zero Verus required)"
cargo test --workspace $OFFLINE_FLAG

echo "==> [5/5] Verus verification (tlog-core)"
if [[ ! -x "$VERUS_BIN/cargo-verus" ]]; then
  echo "ERROR: $VERUS_BIN/cargo-verus not accessible" >&2
  exit 1
fi

RUSTUP_HOME="/opt/bon/rustup" \
RUSTUP_TOOLCHAIN="1.99.1-aarch64-apple-darwin" \
PATH="$VERUS_BIN:/opt/bon/cargo/bin:$PATH" \
  "$VERUS_BIN/cargo-verus" verify $OFFLINE_FLAG --manifest-path crates/tlog-core/Cargo.toml

echo "==> [5b/5] Exact-line non-vacuity sentinel check (MUST fail with exactly 1 error at NON_VACUITY_SENTINEL)"
SENTINEL_LINE="$(grep -n '// NON_VACUITY_SENTINEL:' crates/tlog-core/src/lib.rs | head -n 1 | cut -d: -f1)"
EXPECTED_LINE=$((SENTINEL_LINE + 1))
WITNESS_OUT="$(mktemp)"
trap 'rm -f "$WITNESS_OUT"' EXIT
if RUSTUP_HOME="/opt/bon/rustup" \
   RUSTUP_TOOLCHAIN="1.99.1-aarch64-apple-darwin" \
   PATH="$VERUS_BIN:/opt/bon/cargo/bin:$PATH" \
   "$VERUS_BIN/cargo-verus" verify $OFFLINE_FLAG --manifest-path crates/tlog-core/Cargo.toml --features non_vacuity_witness >"$WITNESS_OUT" 2>&1; then
  echo "ERROR: non_vacuity_witness unexpectedly passed Verus (vacuous proof!)" >&2
  exit 1
fi
if ! grep -qE "verification results:: [0-9]+ verified, 1 errors" "$WITNESS_OUT" || ! grep -q "due to 1 previous error" "$WITNESS_OUT"; then
  echo "ERROR: non_vacuity_witness did NOT fail with exactly 1 single assertion error!" >&2
  cat "$WITNESS_OUT" >&2
  exit 1
fi
if ! grep -q "crates/tlog-core/src/lib.rs:${EXPECTED_LINE}:" "$WITNESS_OUT"; then
  echo "ERROR: non_vacuity_witness failed at a different line than lib.rs:${EXPECTED_LINE}!" >&2
  cat "$WITNESS_OUT" >&2
  exit 1
fi

echo "ALL CHECKS PASSED (sentinel verified failing exclusively at lib.rs:${EXPECTED_LINE})"
