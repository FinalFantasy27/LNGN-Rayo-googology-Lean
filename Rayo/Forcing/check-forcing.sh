#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
REPO_ROOT="$(cd "$ROOT/../.." && pwd)"
UPSTREAM="$(cd "${TOPOLOGY_DIR:?Set TOPOLOGY_DIR to topology-by-example/lean at the pinned revision}" && pwd)"
test "$(git -C "$(dirname "$UPSTREAM")" rev-parse HEAD)" = 15b46a0a8b8a241b2688bb234f55f6d3f7da11e8
lean --version | grep -F 'version 4.37.0-rc1'
test "$(git -C "$UPSTREAM/.lake/packages/mathlib" rev-parse HEAD)" = d747d5237e0ed5c590edf2e8a9bf17702373c0a4
cd "$UPSTREAM"
lake build \
  TopologyByExample.Forcing.Logic.Realize:olean \
  TopologyByExample.Forcing.Preservation.PartialFunctions:olean \
  TopologyByExample.Forcing.Preservation.AddSubsets:olean \
  TopologyByExample.Forcing.Preservation.Closed:olean \
  TopologyByExample.Forcing.Preservation.Cardinals:olean \
  TopologyByExample.Forcing.Combinatorics.Axioms:olean \
  TopologyByExample.Forcing.Cohen.NotCH:olean \
  TopologyByExample.Forcing.Poset.Superset:olean \
  TopologyByExample.Forcing.Sentences.Blocks:olean \
  TopologyByExample.Forcing.Constructible.CountableModel:olean \
  TopologyByExample.Forcing.Constructible.GCH:olean
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT
cp "$REPO_ROOT/LNGN/Repairs/SingleVariable/Core.lean" "$TMP/Core.lean"
cp "$ROOT/"*.lean "$TMP/"
cp "$REPO_ROOT/LNGN/Repairs/Parameterized/ParameterTruth.lean" "$TMP/"
cd "$UPSTREAM"
export LEAN_PATH="$TMP:${LEAN_PATH:-}"
lake env lean -o "$TMP/Core.olean" "$TMP/Core.lean"
for f in GeneralizedCohen FirstFailureFormula GroundModel; do
  lake env lean -o "$TMP/$f.olean" "$TMP/$f.lean"
done
lake env lean -o "$TMP/ParameterTruth.olean" "$TMP/ParameterTruth.lean"
if grep -E 'sorryAx|^[[:space:]]*axiom[[:space:]]|\bsorry\b|\badmit\b' "$TMP/"*.lean; then
  echo 'Forbidden proof placeholder or axiom found.' >&2
  exit 1
fi
echo 'Forcing, Rayo, and parameterized semantic modules checked successfully.'
