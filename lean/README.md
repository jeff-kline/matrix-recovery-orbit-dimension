# Lean formalization of Lemma 9

This folder proves Lemma 9 ("Successive pivots") of the paper in Lean 4, with every step checked and no added assumptions. The proof follows Appendix A of the paper, with three changes. The entry bound for `Q diag(θ) Q` uses sums of squares and convexity in place of Schatten norms. The minors are related to the pivots by a column operation, without inverse matrices. After a diagonal error becomes large, the sum of powers is replaced by a constant instead of being frozen.

The theorem is `SuccessivePivots.successive_pivots` in `SuccessivePivots/Theorems.lean`. No other result of the paper is formalized. This work was added after version 1.0.0 and is not part of it.

- `SuccessivePivots/Defs.lean`: definitions used in the statement.
- `SuccessivePivots/Elimination.lean`: deleting one coordinate from a projection, and facts on its rows.
- `SuccessivePivots/EntryBound.lean`: a bound on even powers of the entries of `Q diag(θ) Q`.
- `SuccessivePivots/OrderedSample.lean`: splitting and counting ordered choices without replacement.
- `SuccessivePivots/ProcessDefs.lean`: the deletion process and the sum of powers that the proof follows.
- `SuccessivePivots/GrowthScalar.lean`, `GrowthMean.lean`, `GrowthDiag.lean`, `GrowthOff.lean`, `OneStep.lean`: the growth of that sum in one deletion.
- `SuccessivePivots/Residual.lean`, `Minors.lean`: the remaining matrix is a projection, and pivots are ratios of principal minors.
- `SuccessivePivots/Center.lean`, `Process.lean`: the mean of the diagonal, and the probability that a diagonal error becomes large.
- `SuccessivePivots/Theorems.lean`: Lemma 9, put together from these parts.
- `SuccessivePivots/Example.lean`: a family of projections that satisfies all hypotheses, so the lemma is not vacuous.
- `SuccessivePivotsAudit.lean`: prints the axioms used by the audited declarations.
- `scripts/build.sh`: the build used by CI. It fails on any warning.

Lean and Mathlib v4.36.0, pinned in `lean-toolchain` and `lake-manifest.json`.
