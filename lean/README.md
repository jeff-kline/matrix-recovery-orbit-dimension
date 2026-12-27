# Lean formalization

This folder proves parts of the paper in Lean 4, with every step checked and no added assumptions. The main ones are Theorem 3, on exact recovery, for every list of singular values, and Theorem 1(b), that approximate recovery is impossible below its threshold. The others are Lemma 9 and a theorem on local uniqueness for a fixed matrix. A [table](../README.md#formal-verification) says what is formalized for each numbered result of the paper.

## A matrix with prescribed singular values is determined by slightly more than $D$ entries

Let $S$ be the diagonal matrix of a list $s_1, \dots, s_n$ of nonnegative singular values, with no bound on their size, and let $X = USV^\top$ with independent Haar matrices $U$ and $V$. Let $D$ be the number of pairs $i \lt j$ with $s_i + s_j \ne 0$ plus the number of pairs $i \lt j$ with $s_i \ne s_j$. Let $\delta > 0$ and $\varepsilon > 0$, and reveal the entries of $X$ at a uniformly random set of $m$ positions, independent of $X$, where $m \ge D + \delta n^2$. If $n$ is large enough, depending only on $\delta$ and $\varepsilon$, then except with probability at most $\varepsilon$ the matrix $X$ is the only matrix with these singular values that has the revealed entries. This is Theorem 3(b) of the paper. The theorem is `OrthogonalCompletion.random_matrix_determined` in `OrthogonalCompletion/Spectrum.lean`. A [comparison of the statement with the paper](../audit/lean-statement-check-5.md) is in the audit folder.

The theorem is about uniqueness. It does not give a way to find $X$.

The outline is that of the paper: delete two rows or two columns, show that the revealed entries determine the rest locally, rotate two rows and two columns to find each missing entry up to sign, and settle the signs with a fourth moment. Several steps are done differently.

- The local condition after deleting two rows is checked at one matrix for each list of singular values and each pair of rows. It is built from the matrix of the discrete Hartley transform and a random coloring of its columns with a fixed number of colors, in place of concentration for random orthogonal matrices.
- The paper follows other matrices with the same revealed entries along analytic curves. In Lean the two rotation angles run over a grid of three by three points, which every set of positive area contains.
- A packing argument on the set of matrices $USV^\top$ shows that for almost no $X$ there is such a matrix at which a generic condition fails.

Files:

- `OrthogonalCompletion/Coloring.lean`, `FlatBlocks.lean`, `Assignment.lean`, `RowWitness.lean`, `RowBlocks.lean`, `RowRigid.lean`: the local condition after deleting two rows.
- `OrthogonalCompletion/CayleyPath.lean`, `OrbitChart.lean`, `OrbitLocal.lean`: coordinates from the Cayley transform, and the local estimate that follows from the rank condition.
- `OrthogonalCompletion/OrbitPacking.lean`, `OrbitAlternatives.lean`: the packing argument.
- `OrthogonalCompletion/TwoAngles.lean`, `TwoRotations.lean`: the two rotations and the grid.
- `OrthogonalCompletion/RowPlane.lean`, `RowSpace.lean`: the subspace in which a deleted row must lie.
- `OrthogonalCompletion/RowCounts.lean`, `WeightedSets.lean`, `TwoLinks.lean`: with high probability every row has enough revealed entries, and every missing position completes two rectangles.
- `OrthogonalCompletion/EntryWitness.lean`, `Entries.lean`: entries at different positions have different squares, and the signs.
- `OrthogonalCompletion/Recovery.lean`, `Spectrum.lean`: the theorem, put together from these parts.

## A random orthogonal matrix is determined by slightly more than half of its entries

This is the case $S = I$, stated for a Haar matrix $X$. It has its own proof, which does not use the theorem above.

Let $\delta > 0$ and $\varepsilon > 0$. Draw an orthogonal matrix $X$ of order $n$ from Haar measure, and reveal its entries at a uniformly random set of $m$ positions, independent of $X$, where $m \ge n(n-1)/2 + \delta n^2$. If $n$ is large enough, depending only on $\delta$ and $\varepsilon$, then except with probability at most $\varepsilon$ the matrix $X$ is the only orthogonal matrix with these entries. The theorem is `OrthogonalCompletion.random_orthogonal_determined` in `OrthogonalCompletion/TitleTheorem.lean`.

The theorem is about uniqueness. It does not give a way to find $X$. In the paper $X = UV^\top$ with independent Haar matrices $U$ and $V$. Such a product is again a Haar matrix, and the theorem in this form is `OrthogonalCompletion.random_orthogonal_product_determined` in `OrthogonalCompletion/Impossibility.lean`. A [comparison of the statement with the paper](../audit/lean-statement-check-3.md) is in the audit folder.

The proof follows the outline that the paper gives for the orthogonal case: delete two rows, show that the revealed entries determine the other rows locally, and rotate the two rows. Three steps are done differently. A polynomial condition is carried from one orthogonal matrix to almost all of them by products of reflections. The local condition is checked at one explicit matrix of each order, the matrix of the discrete Hartley transform, instead of at a random one. A packing argument, in place of charts and Hausdorff measure, shows that almost no $X$ has a completion at which the local condition fails.

- `OrthogonalCompletion/RandomOrthogonal.lean`: definitions for the statement, and a Haar measure of total mass one.
- `OrthogonalCompletion/PolynomialNull.lean`: the zeros of a nonzero polynomial have volume zero.
- `OrthogonalCompletion/Reflections.lean`, `OrthogonalGroupNull.lean`: the same on the orthogonal group, for the polynomials needed here.
- `OrthogonalCompletion/CosineMatrix.lean`: the matrix of the discrete Hartley transform.
- `OrthogonalCompletion/Good.lean`, `GoodDet.lean`, `GoodMasks.lean`: the local condition, and the proof that for most sets of positions almost every orthogonal matrix satisfies it.
- `OrthogonalCompletion/Packing.lean`, `Alternatives.lean`: the packing argument.
- `OrthogonalCompletion/PlaneRotation.lean`, `Rotation.lean`: the rotation of two rows.
- `OrthogonalCompletion/Positions.lean`: with high probability each missing position completes a rectangle whose other three corners are revealed.
- `OrthogonalCompletion/TitleTheorem.lean`: the theorem, put together from these parts.

## No method recovers the matrix from fewer than $D$ entries

Let $S$ be the diagonal matrix of any list $s_1, \dots, s_n$ of nonnegative singular values, and let $X = USV^\top$ with independent Haar matrices $U$ and $V$. Let $D$ be the number of pairs $i \lt j$ with $s_i + s_j \ne 0$ plus the number of pairs $i \lt j$ with $s_i \ne s_j$. Reveal the entries of $X$ at fewer than $D$ positions. Then every measurable function of these entries and of an independent random seed equals $X$ with probability zero. The function may depend on $S$ and on the positions in any way. This holds at every order $n$. For fixed positions the theorem is `OrthogonalCompletion.exact_recovery_impossible`, and for a uniformly random set of $m \lt D$ positions it is `OrthogonalCompletion.successProbability_eq_zero`. Both are in `OrthogonalCompletion/Impossibility.lean`. The paper's formula for $D$ is `OrthogonalCompletion.exactCount_formula`.

The theorem is about exact recovery. For approximate recovery see the next section. A [comparison of the statement with the paper](../audit/lean-statement-check-4.md) is in the audit folder.

The idea is that of the paper. Where the revealed entries have maximal rank, there are directions in which $X$ moves and they do not, so a function of them is right at most once along each such line. The details differ. The paper covers the set of maximal rank by countably many charts. In Lean each pair $(U, V)$ gets coordinates from the matrix exponential, a change of variables from the inverse function theorem makes the lines straight, and the local statement is averaged over the orthogonal group. The rank is shown to be maximal almost everywhere with polynomials and products of reflections.

- `OrthogonalCompletion/OrbitDefs.lean`: definitions of $USV^\top$, of $D$, and of the tangent space.
- `OrthogonalCompletion/ExactCount.lean`: the formula for $D$, and its value $n(n-1)/2$ for orthogonal matrices.
- `OrthogonalCompletion/OrbitTangent.lean`: the tangent space has dimension $D$.
- `OrthogonalCompletion/RankGram.lean`, `GenericRank.lean`: the revealed entries have maximal rank on the tangent space for almost all $U$ and $V$.
- `OrthogonalCompletion/RankLinear.lean`, `RankLemma.lean`: some coordinates of a map, of maximal rank smaller than the rank of the map, do not determine the map near a point, except on a set of volume zero.
- `OrthogonalCompletion/RotationPath.lean`, `OrbitPath.lean`: the coordinates from the matrix exponential.
- `OrthogonalCompletion/HaarProduct.lean`: products and inverses of random orthogonal matrices.
- `OrthogonalCompletion/Averaging.lean`: from the local statement to probability zero.
- `OrthogonalCompletion/Impossibility.lean`: the theorems, put together from these parts.

## No method comes close to the matrix below the approximate threshold

Let the singular values lie in $[0, L]$ for a fixed $L$, and suppose that the laws of the $2n$ numbers $\pm s_i$ converge to a probability law $\nu$. Let $d(\nu) = 1 - \sum_x \nu(\lbrace x \rbrace)^2$. Reveal the entries of $X = USV^\top$ at a uniformly random set of $m$ positions, where $U$ and $V$ are independent Haar matrices and $m / n^2$ tends to a number $b \lt d(\nu)$. Then there is $\varepsilon \gt 0$ such that the probability that a method returns a matrix within $\varepsilon \sqrt n$ of $X$ in Frobenius norm tends to zero, uniformly over all methods. A method is any measurable function of the revealed entries and of an independent random seed, and it may depend on $S$ and on the positions in any way. This is Theorem 1(b) of the paper. The theorem is `OrthogonalCompletion.approximate_recovery_impossible` in `OrthogonalCompletion/Approximate.lean`. A [comparison of the statement with the paper](../audit/lean-statement-check-6.md) is in the audit folder.

The outline is that of the paper. Many directions move $X$ at a definite speed, and a random sample sees them. Few pairs $(U, V)$ give a matrix close to a fixed one. A comparison of volumes then bounds the probability of success. The paper proves a bound for lists of guesses and for an accuracy that may depend on $n$. In Lean there is one guess and $\varepsilon$ is fixed while $n$ grows, so a factor $C^{n^2}$ is absorbed by a small $\varepsilon$. The differences are these.

- The singular values are cut into blocks of a fixed width, and a direction counts as fast if the blocks alone show that its speed is at least that width. In the paper each speed has its own cost.
- Haar measure is compared with volume, in the coordinates of the Cayley transform, by averaging over translations of a small cube. The volume of the orthogonal group is not needed.
- The even spread of the singular vectors comes from moments, computed from the invariance of Haar measure under rotations of two columns, in place of concentration of measure.
- The revealed entries are completed by entries of $U$ and $V$ to a square system of quadratic equations. Its regular solutions are counted by a short argument on determinants, in place of Bézout's theorem.
- Lemmas 8 and 10 of the paper are not needed. Lemma 9 is used.

Files:

- `OrthogonalCompletion/ApproximateDefs.lean`, `Approximate.lean`: the definitions and the theorem.
- `OrthogonalCompletion/FastDirections.lean`, `FastProjection.lean`, `BlockCount.lean`: the fast directions, the projection onto them, and their number in the limit.
- `OrthogonalCompletion/HaarMoments.lean`: random orthogonal matrices are evenly spread.
- `OrthogonalCompletion/DetBound.lean`, `FastMasksDet.lean`, `FastMasks.lean`: most sets of positions see the fast directions.
- `OrthogonalCompletion/ExtraRows.lean`: completing the revealed entries to a square system.
- `OrthogonalCompletion/CayleyIdentity.lean`, `CayleyDerivative.lean`, `CayleyVolume.lean`, `HaarAverage.lean`, `ChartMeasure.lean`: Haar measure and volume.
- `OrthogonalCompletion/ChartMap.lean`, `ChartMapCount.lean`, `ChartMapDerivative.lean`, `QuadraticPreimages.lean`, `Multiplicity.lean`: the square system in coordinates, the number of its regular solutions, and the change of variables.
- `OrthogonalCompletion/NearbyPairs.lean`, `NearbyPairsBall.lean`, `NearbyPairsFrob.lean`: covering the pairs whose matrix is close to a fixed one.
- `OrthogonalCompletion/FixedMask.lean`, `MaskAverage.lean`: the bound for one set of positions, and the average over the positions and the seed.

## Lemma 9

The theorem is `SuccessivePivots.successive_pivots` in `SuccessivePivots/Theorems.lean`. The proof follows Appendix A of the paper, with three changes. The entry bound for $Q \mathrm{diag}(\theta) Q$ uses sums of squares and convexity in place of Schatten norms. The minors are related to the pivots by a column operation, without inverse matrices. After a diagonal error becomes large, the sum of powers is replaced by a constant instead of being frozen.

- `SuccessivePivots/Defs.lean`: definitions used in the statement.
- `SuccessivePivots/Elimination.lean`: deleting one coordinate from a projection, and facts on its rows.
- `SuccessivePivots/EntryBound.lean`: a bound on even powers of the entries of $Q \mathrm{diag}(\theta) Q$.
- `SuccessivePivots/OrderedSample.lean`: splitting and counting ordered choices without replacement.
- `SuccessivePivots/ProcessDefs.lean`: the deletion process and the sum of powers that the proof follows.
- `SuccessivePivots/GrowthScalar.lean`, `GrowthMean.lean`, `GrowthDiag.lean`, `GrowthOff.lean`, `OneStep.lean`: the growth of that sum in one deletion.
- `SuccessivePivots/Residual.lean`, `Minors.lean`: the remaining matrix is a projection, and pivots are ratios of principal minors.
- `SuccessivePivots/Center.lean`, `Process.lean`: the mean of the diagonal, and the probability that a diagonal error becomes large.
- `SuccessivePivots/Theorems.lean`: Lemma 9, put together from these parts.
- `SuccessivePivots/Example.lean`: a family of projections that satisfies all hypotheses, so the lemma is not vacuous.

## Local uniqueness for a fixed matrix

This is the remark on Hadamard matrices at the end of the section "Exact recovery", for a larger class of matrices and with a rate. Fix $C$ and $\delta > 0$. Let $X$ be an orthogonal matrix of order $n$ whose entries have squares at most $C n^{-2/5}$. Reveal its entries at a uniformly random set of $m$ positions, where $m \ge (1/2 + \delta) n^2$. Except with probability at most $B n^{-22/5}$, where $B$ depends only on $C$ and $\delta$, the matrix $X$ is isolated among the orthogonal matrices with the same revealed entries. The theorem is `OrthogonalCompletion.orthogonal_locally_determined`. The case $X = H/\sqrt{n}$ for a Hadamard matrix $H$ is `OrthogonalCompletion.hadamard_locally_determined`. Both are in `OrthogonalCompletion/LocalUniqueness.lean`.

The result is local. It does not say that $X$ is the only orthogonal matrix with these entries. The paper's lemma "Local uniqueness" concerns tangent directions, which is a stronger property, and is not what is proved here.

- `OrthogonalCompletion/Defs.lean`: isolated matrices, and the probability of a property of a random set of positions.
- `OrthogonalCompletion/SetSample.lean`: Lemma 9 for random sets in place of ordered choices.
- `OrthogonalCompletion/NormalProjection.lean`: the projection onto the normal space at a matrix with orthonormal rows, and its rank.
- `OrthogonalCompletion/Separation.lean`: if the part of that projection on the missing positions is positive definite, the matrix is isolated. The proof is a finite estimate, without the implicit function theorem.
- `OrthogonalCompletion/LocalUniqueness.lean`: the two theorems, and a version for rectangular matrices with orthonormal rows.
- `OrthogonalCompletion/Example.lean`: Hadamard matrices of every order $2^k$, so the theorem is not vacuous.

## Checks

- `SuccessivePivotsAudit.lean`, `OrthogonalCompletionAudit.lean`: print the axioms used by the audited declarations.
- `scripts/build.sh`: the build used by CI. It fails on any warning.

Lean and Mathlib v4.36.0, pinned in `lean-toolchain` and `lake-manifest.json`.
