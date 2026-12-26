# Lean formalization (work in progress)

This branch develops a Lean 4 proof of Lemma 9 ("Successive pivots") of the paper. It is unfinished: while the file `ALLOW_SORRY` exists, the lemma is stated in `SuccessivePivots/Theorems.lean` and not yet proved. Nothing on this branch is part of version 1.0.0.

- `SuccessivePivots/Defs.lean`: definitions used in the statement.
- `SuccessivePivots/Elimination.lean`: deleting one coordinate from a projection, and facts on its rows.
- `SuccessivePivots/EntryBound.lean`: a bound on even powers of the entries of `Q diag(θ) Q`.
- `SuccessivePivots/OrderedSample.lean`: splitting and counting ordered choices without replacement.
- `SuccessivePivots/Theorems.lean`: the statement of Lemma 9.
- `SuccessivePivotsAudit.lean`: prints the axioms used by the audited declarations.
- `scripts/build.sh`: the build used by CI.

Lean and Mathlib v4.36.0, pinned in `lean-toolchain` and `lake-manifest.json`.
