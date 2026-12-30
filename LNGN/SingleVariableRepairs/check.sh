#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
MATHLIB_DIR="${MATHLIB_DIR:?Set MATHLIB_DIR to the pinned Mathlib v4.19.0 checkout}"
MATHLIB_DIR="$(cd "$MATHLIB_DIR" && pwd)"
test "$(git -C "$MATHLIB_DIR" rev-parse HEAD)" = c44e0c8ee63ca166450922a373c7409c5d26b00b
lean --version | grep -F 'version 4.19.0'
lean "$ROOT/Core.lean"
(cd "$MATHLIB_DIR" && lake env lean "$ROOT/MathlibBridge.lean")
(cd "$MATHLIB_DIR" && lake env lean "$ROOT/Strength.lean")
if grep -nE '^[[:space:]]*axiom[[:space:]]|\bsorry\b|\badmit\b' "$ROOT"/*.lean; then
  echo 'Forbidden proof placeholder or axiom found.' >&2
  exit 1
fi
echo 'Single-variable source modules checked successfully.'
