# Parameterized Henkin repair: semantic core

`ParameterTruth.lean` defines a parameter-dependent witness operation and proves two semantic consequences: recovery of the pure first-order satisfaction relation via an indicator formula, and selection from nonempty sets in the stated transitive-model setting.

The indicator uses distinct marker parameters `t` and `f`; truth is decoded by equality of the selected witness with `t`. The theorems are conditional on `ParameterWitness`. The source-code translation, full expanded-language replacement scheme, and complete LNGN model construction are developed mathematically in `Documentation/PARAMETERIZED_REPAIR.md`, not fully deep-embedded here.

**Toolchain:** Lean 4.37.0-rc1, using the pinned `DRMacIver/topology-by-example` environment. Reproduction is included in `Rayo/Forcing/check-forcing.sh`.
