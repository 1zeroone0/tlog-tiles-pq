#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT"

MODE="all"
case "${1:-}" in
  ""|--all) MODE="all" ;;
  --stock-only) MODE="stock" ;;
  --verus-only) MODE="verus" ;;
  *)
    echo "Usage: $0 [--all | --stock-only | --verus-only]" >&2
    exit 2
    ;;
esac


OFFLINE_FLAG=""
if [[ "${CARGO_OFFLINE:-0}" == "1" ]]; then
  OFFLINE_FLAG="--offline"
fi

# Resolve Verus binary directory from env, or PATH.
if [[ -z "${VERUS_BIN:-}" ]]; then
  if command -v cargo-verus >/dev/null 2>&1; then
    VERUS_BIN="$(dirname "$(command -v cargo-verus)")"
  fi
fi

# Locked contract SHA-256 pins (owner-approved v0.1.1 envelope; agents may NOT edit silently).
SPEC_SHA256="3842f71b3f22a3d1667ec3971cf4f5964ee13bb23c74c3d9d6b7bb251d3f3996"
CONTRACT_SHA256="5b34895404f0575515aa7961f5572d413e367f94deaddb8f049642471a0ed818"

sha256_file() {
  if command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | awk '{print $1}'
  else
    sha256sum "$1" | awk '{print $1}'
  fi
}

echo "==> [0/5] Contract SHA-256 integrity check"
if [[ "$(sha256_file crates/tlog-core/src/spec.rs)" != "$SPEC_SHA256" ]]; then
  echo "ERROR: pinned crates/tlog-core/src/spec.rs was modified!" >&2
  exit 1
fi
if [[ "$(sha256_file crates/tlog-core/src/contract.rs)" != "$CONTRACT_SHA256" ]]; then
  echo "ERROR: pinned crates/tlog-core/src/contract.rs was modified!" >&2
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

scan_forbidden '\b(assume|admit|assume_specification)\b|assume_|axiom[[:space:]]+fn|verifier::external|#\[verifier\(|external_body|exec_allows_no_decreases_clause|\bunsafe\b|#\[path|include!' crates/tlog-core/src "verification/soundness escape hatch"
scan_forbidden '\[patch' Cargo.toml "vstd/dependency patch override"

# Conditional compilation could show Verus different code from the code that ships. Only tests and
# the sentinel need it, so any other mention of `cfg` fails.
if ! find crates/tlog-core/src -name '*.rs' -exec awk '
    /cfg/ && !/^#\[cfg\((test|feature = "non_vacuity_witness")\)\]$/ {
      print FILENAME ":" FNR ": " $0
      bad = 1
    }
    END { exit bad }' {} + >&2; then
  echo "ERROR: forbidden conditional compilation in crates/tlog-core/src" >&2
  exit 1
fi

if find crates/tlog-core -name 'build.rs' | grep -q .; then
  echo "ERROR: build.rs is forbidden in tlog-core!" >&2
  exit 1
fi

if [[ "$MODE" == "all" || "$MODE" == "stock" ]]; then
  echo "==> [2/5] cargo fmt --check"
  cargo fmt --all -- --check

  echo "==> [3/5] cargo clippy --workspace --all-targets -- -D warnings"
  cargo clippy --workspace --all-targets $OFFLINE_FLAG -- -D warnings

  echo "==> [4/5] Stock cargo test --workspace (zero Verus required)"
  cargo test --workspace $OFFLINE_FLAG
fi

if [[ "$MODE" == "all" || "$MODE" == "verus" ]]; then
  echo "==> [5/5] Verus verification (tlog-core)"
  if [[ -z "${VERUS_BIN:-}" || ! -x "$VERUS_BIN/cargo-verus" ]]; then
    echo "ERROR: cargo-verus not found (set VERUS_BIN or put cargo-verus on PATH)" >&2
    exit 1
  fi

  VERUS_ENV_PREFIX=(env "PATH=$VERUS_BIN:$PATH")
  if [[ -n "${VERUS_RUSTUP_HOME:-}" ]]; then
    VERUS_ENV_PREFIX+=("RUSTUP_HOME=$VERUS_RUSTUP_HOME")
  fi
  if [[ -n "${VERUS_TOOLCHAIN:-}" ]]; then
    VERUS_ENV_PREFIX+=("RUSTUP_TOOLCHAIN=$VERUS_TOOLCHAIN")
  else
    VERUS_ENV_PREFIX+=("RUSTUP_TOOLCHAIN=1.99.1-aarch64-apple-darwin")
  fi

  VERUS_OUT="$(mktemp)"
  WITNESS_OUT="$(mktemp)"
  trap 'rm -f "$VERUS_OUT" "$WITNESS_OUT"' EXIT

  # If nothing changed since the last run, cargo replays old output instead of proving anything.
  "${VERUS_ENV_PREFIX[@]}" cargo clean $OFFLINE_FLAG -p tlog-core
  "${VERUS_ENV_PREFIX[@]}" \
    "$VERUS_BIN/cargo-verus" verify $OFFLINE_FLAG --manifest-path crates/tlog-core/Cargo.toml | tee "$VERUS_OUT"
  if ! grep -qE "verification results:: [1-9][0-9]* verified, 0 errors" "$VERUS_OUT"; then
    echo "ERROR: cargo-verus verify did not report positive verified count with 0 errors!" >&2
    exit 1
  fi
  VERIFIED="$(grep -oE "[0-9]+ verified, 0 errors" "$VERUS_OUT")"
  if ! grep -qF "**$VERIFIED**" VERIFICATION.md; then
    echo "ERROR: VERIFICATION.md does not say: $VERIFIED" >&2
    exit 1
  fi

  echo "==> [5b/5] Exact-line non-vacuity sentinel check (MUST fail with exactly 1 error at NON_VACUITY_SENTINEL)"
  SENTINEL_LINE="$(grep -n '// NON_VACUITY_SENTINEL:' crates/tlog-core/src/lib.rs | head -n 1 | cut -d: -f1)"
  EXPECTED_LINE=$((SENTINEL_LINE + 1))
  if "${VERUS_ENV_PREFIX[@]}" \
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
else
  echo "STOCK CHECKS PASSED (run without --stock-only for Verus verification)"
fi
