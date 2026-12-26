# Lean formalization (work in progress)

This branch develops a Lean 4 proof of Lemma 9 ("Successive pivots") of the paper. It is unfinished: while the file `ALLOW_SORRY` exists, the proof has gaps, marked `sorry`, and the lemma is not yet proved. Nothing on this branch is part of version 1.0.0.

- `SuccessivePivots/Defs.lean`: definitions used in the statement.
- `SuccessivePivots/Elimination.lean`: deleting one coordinate from a projection, and facts on its rows.
- `SuccessivePivots/EntryBound.lean`: a bound on even powers of the entries of `Q diag(θ) Q`.
- `SuccessivePivots/OrderedSample.lean`: splitting and counting ordered choices without replacement.
- `SuccessivePivots/ProcessDefs.lean`: the deletion process and the sum of powers that the proof follows.
- `SuccessivePivots/OneStep.lean`: the growth of that sum in one deletion.
- `SuccessivePivots/Residual.lean`, `Minors.lean`: the remaining matrix is a projection, and pivots are ratios of principal minors.
- `SuccessivePivots/Center.lean`, `Process.lean`: the mean of the diagonal, and the probability that a diagonal error becomes large.
- `SuccessivePivots/Theorems.lean`: Lemma 9, put together from these parts.
- `SuccessivePivots/Example.lean`: a family of projections that satisfies all hypotheses, so the lemma is not vacuous.
- `SuccessivePivotsAudit.lean`: prints the axioms used by the audited declarations.
- `scripts/build.sh`: the build used by CI.

Lean and Mathlib v4.36.0, pinned in `lean-toolchain` and `lake-manifest.json`.
