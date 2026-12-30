# Forcing and model-relative Rayo formalization

This subproject formalizes a generalized Cohen forcing construction, a fixed first-order formula for the first failure of GCH along the aleph sequence, and the resulting model-relative Rayo unboundedness theorem.

**Toolchain:** Lean 4.37.0-rc1. It uses `DRMacIver/topology-by-example` at commit `15b46a0a8b8a241b2688bb234f55f6d3f7da11e8`, with Mathlib commit `d747d5237e0ed5c590edf2e8a9bf17702373c0a4`.

Run `check-forcing.sh` with `TOPOLOGY_DIR` pointing to the `lean` directory of that exact upstream checkout. `Core.lean` is copied from the single-variable component because the two subprojects use different Lean toolchains and cannot share compiled artifacts.
