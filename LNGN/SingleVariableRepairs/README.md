# Single-variable Henkin repair

This subproject contains the equality-fragment counterexample, the single-free-variable witness semantics, the LNGN finite-definability core, the Mathlib first-order bridge, and ordinal lemmas used in the consistency-strength analysis.

**Toolchain:** Lean 4.19.0. `MathlibBridge.lean` and `Strength.lean` use Mathlib at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`; `Core.lean` imports `Std` only.

Run `check.sh` with `MATHLIB_DIR` set to that exact Mathlib checkout. The source checks do not deep-embed the complete LNGN theory or prove the full equiconsistency theorem in Lean; see the root README and `Documentation/SINGLE_VARIABLE_AND_RAYO_RESULTS.md`.
