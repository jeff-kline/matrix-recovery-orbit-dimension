# A random orthogonal matrix is determined by about half of its entries

Jeffery Kline

**Status: version 1.1.0 admitted 2026-12-27.** Tag [`v1.1.0`](https://github.com/jeff-kline/matrix-recovery-orbit-dimension/releases/tag/v1.1.0), version DOI [10.5281/zenodo.25682922](https://doi.org/10.5281/zenodo.25682922), all versions [10.5281/zenodo.25664658](https://doi.org/10.5281/zenodo.25664658). The archive has been verified. Admission is a release decision, not peer review. Process-separated AI reviews have examined the proofs of all numbered results, in parts, and the [review record](audit/README.md) lists the findings and corrections. No independent human expert has examined them. [Read the paper (PDF)](paper/main.pdf) · [What the proofs rest on](VERIFICATION.md) · [Release record](ADMISSION.md)

An orthogonal matrix of order $n$ has $n^2$ entries but only $n(n-1)/2$ degrees of freedom, so about half of its entries should determine the rest. We prove this for a uniformly random orthogonal matrix and a random set of its entries. We then answer the same question for matrices with any prescribed singular values and uniformly random singular vectors. There are two answers, one for approximate recovery and one for exact recovery.

For approximation, let the singular values $s_i$ be bounded, suppose that the $2n$ numbers $\pm s_i$ have a limiting distribution, and let $w_1,w_2,\dots$ be the masses of its atoms. If a fraction $b$ of the entries is revealed, the matrix can be recovered with vanishing average error when $b\ge d=1-\sum_j w_j^2$, and it cannot when $b<d$. At or above $d$, a polynomial-time algorithm succeeds without being told the singular values, even if a vanishing fraction of the revealed entries is corrupted. Below $d$, about $(d-b)n^2\log_2(1/\varepsilon)$ further bits are necessary and sufficient to describe the matrix to accuracy $\varepsilon$. The number $d$ is [Voiculescu](https://arxiv.org/abs/math/0103168)'s free entropy dimension, which [He, Chen, Ma, Zhang and Yuan](https://arxiv.org/abs/2611.29179v1) recently found in matrix denoising.

Exact recovery depends on which singular values are equal, however close the others are. Let $D$ be the dimension of the set of matrices with the prescribed singular values. From fewer than $D$ entries, no method recovers the matrix exactly with positive probability. For each fixed $\delta>0$, a random set of $D+\delta n^2$ entries determines it uniquely with probability tending to one. This proof gives no efficient algorithm. A second proof does if the singular values are bounded, the nonzero ones are bounded away from zero, and any two different ones are a fixed distance apart. Then a polynomial-time algorithm, which is not told the singular values, recovers the matrix to any desired accuracy from $D+\delta n^2$ random entries, again with probability tending to one. This second result assumes a recent theorem of [Blanchi](https://hexagonmath.org/abs/2612.06537v1); for orthogonal matrices an earlier theorem of [Jiang and Xu](https://github.com/LabmemJiang/sampled-frame-edges/blob/f3f64cd78e1f41d63525010066ccd766641910ac/main.tex) is enough. The approximate threshold is the same for random Gaussian measurements of a fixed matrix, in the worst case over its singular vectors. For random entries, uniqueness from $D+\delta n^2$ entries and the two impossibility results, below $D$ and below $d$, are also proved in Lean 4.

## What is new

He, Chen, Ma, Zhang and Yuan showed in November 2026 that the number $d$ governs the denoising of large matrices as the noise tends to zero. They also proved the strict inequality that makes the algorithm here work at the threshold itself, for limiting laws without a singular continuous part. For matrices of a given rank, Romanov and Gavish [conjectured](https://arxiv.org/abs/1705.09958v2) that the count of degrees of freedom is asymptotically tight for random linear measurements.

- **Approximate recovery (Theorem 1, principal result).** If $b\ge d$, one randomized polynomial-time algorithm recovers the matrix $X$ with vanishing average error. It is not told the singular values or $b$, and it tolerates a vanishing fraction of arbitrary corruptions. If $b<d$, every method fails with probability tending to one at some fixed accuracy.
- **Missing information (Theorem 2).** With exact data, the least number of further bits that lets a decoder reach accuracy $\varepsilon$ is $(\max(d-b,0)+o(1))n^2\log_2(1/\varepsilon)$, where first $n\to\infty$ and then $\varepsilon\to0$. Theorem 11 gives the count at a resolution that may depend on $n$.
- **Exact recovery (Theorem 3, principal result).** For any singular values, exact recovery has probability zero from fewer than $D$ entries. From $D+\delta n^2$ random entries $X$ is the only matrix with its singular values and the revealed entries, with probability tending to one.
- **Exact recovery in polynomial time (Theorem 4, conditional).** Here the matrix $X$ may be fixed, and only the revealed positions are random. Suppose that the singular values are bounded, that distinct ones stay a fixed distance apart, and from zero, and that the singular vectors are spread evenly over the coordinates. Then one randomized algorithm finds $X$ from $D+\delta n^2$ random entries, with probability tending to one. It returns a matrix within $\varepsilon$ of $X$ in time polynomial in $n$ and $\log(1/\varepsilon)$, for every $\varepsilon$. It is not told the singular values, the rank or $\delta$. Random singular vectors are evenly spread with probability tending to one, and so are those of every Hadamard matrix divided by $\sqrt n$. This assumes a recent theorem of [Blanchi](https://hexagonmath.org/abs/2612.06537v1) on random compressions of projections. For orthogonal matrices an earlier theorem of [Jiang and Xu](https://github.com/LabmemJiang/sampled-frame-edges/blob/f3f64cd78e1f41d63525010066ccd766641910ac/main.tex) is enough. Both are preprints. Theorem 25 also allows some singular values to be close to each other. A matrix of unknown rank about $an$ is found from any fixed fraction above $a(2-a)$ if its positive singular values are bounded and stay away from zero and its singular vectors satisfy a similar condition (Corollary 26).
- **Gaussian measurements (Theorem 5).** The threshold $d$ also holds for random Gaussian measurements of any fixed matrix, in the worst case over its singular vectors. For square matrices of rank about $an$ with bounded singular values this gives the count $a(2-a)$ of Romanov and Gavish, for approximate recovery (Corollary 24).
- **Proofs in Lean 4.** Theorem 3, the second half of Theorem 1 and Lemma 9 are also proved in Lean. A [table](#formal-verification) says what is formalized for each result.

The formula for $d$ is not new. When the singular values are known and the data are exact, the positive halves of Theorems 1 and 5 appear to be within reach of existing theorems, which Section 1.3 names. We found no earlier version of the negative halves or of Theorems 2, 3 and 4 in the [sources we searched](audit/P1-SEARCH-LOG.md). When nothing is revealed, Theorem 2 gives the metric entropy of the set of matrices with the given singular values, and for self-adjoint matrices the corresponding count follows from known results in free probability, one of them due to [Jung](https://arxiv.org/abs/math/0207149v2). Theorem 4 builds on a [theorem of Kline](https://doi.org/10.5281/zenodo.25587756) that adds a linear term to the nuclear norm. That earlier theorem is for random singular vectors and also assumes a theorem of Blanchi. It reaches the count $a(2-a)$ when the rank is at least half the order and the positive singular values are close to a known common value. For Hadamard matrices Theorem 4 is not a record. [Kline](https://doi.org/10.5281/zenodo.25633195) recovers each of them in polynomial time from 42.5% of its entries, using that the entries are signs. The algorithm of Theorem 4 is not told this. Without regard to computing time, a vanishing fraction of the entries [determines](https://doi.org/10.5281/zenodo.25452098) each Hadamard matrix among all Hadamard matrices.

## The two counts

If singular vectors $i$ and $j$ are rotated into each other, the matrix moves at speed $(s_i+s_j)/\sqrt2$ or $|s_i-s_j|/\sqrt2$, according to the sense of the two rotations. The exact count $D$ is the number of nonzero speeds. The approximate count $d$ is the limiting fraction of speeds that stay away from zero. They differ when distinct singular values merge in the limit.

| Singular values | Approximate, $d$ | Exact, limit of $D/n^2$ |
|---|---|---|
| All equal to 1 (orthogonal matrices) | 1/2 | 1/2 |
| Half equal to 1, half zero | 5/8 | 5/8 |
| Half of the form $1+i/n^2$, half zero | 5/8 | 3/4 |
| Half spread over an interval, half zero | 3/4 | 3/4 |
| All distinct and spread over an interval | 1 | 1 |

## What the theorems do not say

- Except for the first half of Theorem 3, which holds at every $n$, the results are limits as $n\to\infty$. There is no rate of convergence and no guarantee of recovery at a given $n$.
- Polynomial time is counted in real arithmetic with singular value decompositions. The algorithms of Theorems 1, 4 and 5 are proofs of principle, and we have not implemented them.
- Theorem 3 proves uniqueness and gives no efficient way to find the matrix. Theorems 4 and 25 give one, but they credit only repeated values that keep a fixed distance from the others, and they need exact data.
- Theorems 1, 2 and 3 need random singular vectors. They say nothing about a particular matrix, such as a normalized Hadamard matrix.
- Theorem 4 applies to each matrix that is fixed before the positions are drawn. It does not say that one set of positions serves all matrices at once. For a fixed Hadamard matrix it finds the matrix, but it does not show that no other orthogonal matrix has the same revealed entries.

## Earlier work

The expression for the free entropy dimension of one variable is classical ([Voiculescu](https://arxiv.org/abs/math/0103168), [Shlyakhtenko](https://arxiv.org/abs/math/0504063)). Its role in denoising is due to [He et al.](https://arxiv.org/abs/2611.29179v1). The iteration behind Theorem 1 refills the revealed entries and then applies a spectral filter whose error is uncorrelated with the noise that it receives. It has the form of an algorithm of [Xue, Yuan, Ma and Ma](https://arxiv.org/abs/1802.03704v1), and He et al. make the same correction to their filter. The analysis of an iteration that reuses the same random entries follows [Kline](https://doi.org/10.5281/zenodo.25587756), and so does the correction of an approximate certificate with entries that were held back. The condition on fixed singular vectors goes back to [Candès and Tao](https://arxiv.org/abs/0903.1476), and the step from random to fixed singular vectors extends path estimates of [Kline](https://doi.org/10.5281/zenodo.25633180). The deletion of coordinates one at a time follows [Blanchi](https://hexagonmath.org/abs/2612.06537v1).

[Eldar, Needell and Plan](https://arxiv.org/abs/1103.5479v1) proved that $2nr-r^2+1$ random linear measurements suffice to recover a fixed matrix of rank $r$ by rank minimization, without regard to computing time. [Amelunxen, Lotz, McCoy and Tropp](https://arxiv.org/abs/1303.6672) located the larger threshold of nuclear-norm minimization for Gaussian measurements, and [Kline](https://doi.org/10.5281/zenodo.25587756) located it for random entries when the singular vectors are random, assuming a theorem of Blanchi for success above the threshold. For random entries, [Tanner and Wei](https://doi.org/10.1137/120876459) observed in simulations that iterative hard thresholding succeeds close to the count, and [Vu, Chunikhina and Raich](https://doi.org/10.1109/TSP.2022.3229644) predicted its local rate of convergence, which Blanchi proved for random singular vectors. Uniqueness of low-rank completion was studied through rigidity theory by [Singer and Cucuringu](https://doi.org/10.1137/090750688), by [Király, Theran and Tomioka](https://arxiv.org/abs/1211.4116) and by [Jackson, Jordán and Tanigawa](https://doi.org/10.1016/j.jctb.2016.07.013). Section 1.3 of the paper has the full comparison.

## Paper

| Claim | Evidence and scope |
|---|---|
| Theorems 4 and 25, Corollary 26 | Proved in the paper, conditional on Theorem 1.1 of Blanchi, or for orthogonal matrices on Theorem 4.1 of Jiang and Xu. |
| All other theorems, propositions and corollaries | Proved in the paper, using the cited results. |

[LaTeX source](paper/main.tex) · [Reviews and corrections](audit/README.md) · [Prior-work searches](audit/P1-SEARCH-LOG.md)

Run `make paper` to build the PDF. [VERIFICATION.md](VERIFICATION.md) says what the build needs and which results the proofs take from other papers.

AI assisted the derivations, the literature search and the exposition under the author's direction.

## Formal verification

The Lean 4 proofs are in [`lean/`](lean/) and use the library Mathlib. The CI build compiles every Lean file there. The files contain no `sorry` (Lean's marker for a missing proof), and the [axiom report](evidence/lean-axioms.txt) for 117 listed declarations shows only Lean's three standard axioms, `propext`, `Classical.choice` and `Quot.sound`. In the second column of the table, "yes" means that the paper proves the result, if needed with the help of results that it cites.

| Result | Proof in the paper | Formalized in Lean 4 |
|---|---|---|
| Theorem 1 (approximate recovery) | yes | partial: part (b), impossibility below $d$ (see below) |
| Theorem 3 (exact recovery) | yes | yes |
| Theorems 5 and 11 (Gaussian measurements, missing bits at a given resolution) | yes | partial: two general facts behind estimate (16), which their proofs use (see below) |
| Lemma 6 (the two counts) | yes | partial: the rank of the derivative and the formula for $D$ (see below) |
| Lemma 7 (volume and covering) | yes | partial: identity (13) and a covering bound for one threshold (see below) |
| Lemma 9 (successive pivots) | yes | yes |
| Lemma 10 (the sample responds to fast directions) | yes | partial: Lemma 9, which its proof uses |
| Lemma 13 (local uniqueness) | yes | partial: Lemma 9, which its proof uses, and condition (21) after two rows are deleted (see below) |
| Lemma 14 (where a deleted row can lie) | yes | partial: its use in the proof of Theorem 3 (see below) |
| Lemma 15 (alternatives) | yes | partial: its first statement (see below) |
| Theorems 4 and 25, Corollary 26, Lemmas 32 and 36 | yes, assuming a theorem of Blanchi, or for orthogonal matrices one of Jiang and Xu | no |
| Theorem 2, and all other lemmas, propositions and corollaries | yes | no |

Lean checks all of Theorem 3, the impossibility half of Theorem 1, and Lemma 9. The other main results need the analysis of an algorithm on random matrices, convex duality, or counts of bits at many resolutions. Formalizing them was outside the budget for this release.

Process-separated AI reviews have checked the paper's proofs. No independent human expert has examined them.

- **Theorem 1(b).** `approximate_recovery_impossible` states part (b) as the paper does, for all measurable methods that know the singular values, the positions and a random seed. The proof treats one guess at a fixed accuracy $\varepsilon$ while $n$ grows, so it does not give Theorem 2 or 11. It is about revealed entries, so it does not give Theorem 5(b), on Gaussian measurements. Part (a), the algorithm, is not formalized.
- **Theorem 3.** `exact_recovery_impossible` and `successProbability_eq_zero` are part (a), for fixed and for random positions. `random_matrix_determined` is part (b), for every list of singular values. `random_orthogonal_determined` is the case of orthogonal matrices, with a separate proof. Part (b) is about uniqueness and gives no way to find $X$.
- **Lemma 6.** `finrank_range_tangentMap` proves that the derivative of $(U,V)\mapsto USV^\top$ has rank $D$ at every point, and `exactCount_formula` is formula (2). Not formalized: that the set of matrices is a manifold, and the limiting law of the speeds.
- **Lemma 7.** `nbp_identity` is identity (13). `exists_ball_cover` covers the pairs $(U,V)$ for which $USV^\top$ is close to a given matrix, as in (11), but it sorts the speeds by one threshold only. The other bounds are not formalized.
- **Theorems 5 and 11.** Estimate (16) is used for Theorem 5(b) and for Theorem 11. `encard_regular_solutions_le` bounds the number of regular solutions of a square system of quadratic equations by $4^k$ for $k$ unknowns, where the paper has $2^k$ from Bézout's theorem. Either bound is enough. `lintegral_abs_det_fderiv_le` is the change of variables inequality for a map that takes each value a bounded number of times. Estimate (16) itself, the counts of bits and Theorem 5(a) are not formalized.
- **Lemmas 13, 14 and 15.** For most sets of positions, `most_masks_rowRigid` proves condition (21) at almost every matrix after any two rows are deleted. The cases of two deleted columns and of no deletion are steps of the proof of Theorem 3(b). `ae_locallyRowGood` combines (21) with Lemma 14 in the form that this proof uses. `ae_alternatives_regular` proves the first statement of Lemma 15 for the generic sets that the proof needs. The analytic maps of Lemma 15 are not formalized, and the Lean proof does not use them.
- **Remark at the end of Section 4.** `orthogonal_locally_determined` and `hadamard_locally_determined` show that slightly more than half of the entries, at random positions, determine a fixed orthogonal matrix with small entries locally, with a rate. This includes every Hadamard matrix divided by $\sqrt n$. "Locally" means that the matrix is isolated among the orthogonal matrices with the same revealed entries.

Some Lean proofs take another route than the paper. The [README of the Lean folder](lean/README.md) gives the statements in words, the differences and the list of files. AI reviewers compared the main formal statements with the paper, and [their reports](audit/README.md) are on file.

## Citation

Jeffery Kline, *A random orthogonal matrix is determined by about half of its entries*, version 1.1.0, 2026, [doi:10.5281/zenodo.25682922](https://doi.org/10.5281/zenodo.25682922). All versions: [doi:10.5281/zenodo.25664658](https://doi.org/10.5281/zenodo.25664658). See the [citation metadata](CITATION.cff) and [correction policy](CORRECTIONS.md).

The paper is also deposited on Hexagon as [hexagon:2612.09216](https://hexagonmath.org/abs/2612.09216) under CC BY 4.0. Hexagon does not assign DOIs, so please cite the version DOI.

## License

The original paper, source and documentation are distributed under the [GNU General Public License, version 3 only](LICENSE). The paper itself (the `.tex` files and `main.pdf` in `paper/`) is also available under CC BY 4.0.
