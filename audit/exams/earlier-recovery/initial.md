STAGE: INITIAL
VERDICT: NOT-BROKEN for both claims. This is a bounded failure search only.

EVIDENCE

1. Write M for the missing-coordinate subspace, S = U Vᵀ for the partial polar factor on the positive spectrum, and N(H) = (I−UUᵀ)H(I−VVᵀ). Taking both one-sided derivatives gives the necessary condition

    ||N(H)||_* ≥ |〈S−A,H〉| + μ||H||_F   for every H in M.

Convexity along each ray makes it sufficient too. Thus a tangent vector in M would refute the claim for every A. The tangent dimension is n²−(n−k)², so strict sampling slack defeats the dimension-forced intersection. For a single affected row with d missing entries, a right singular-space direction supported there is forced if d>n−k. The mean d/n tends to 1−b < (1−a)² < 1−a, and hypergeometric concentration and a union bound exclude this obstruction with high probability. On a single missing coordinate the upper bound on μ is the product of the two complementary projection lengths, tending to 1−a. This is compatible with a small positive constant. If the assumed edge bounds ||N(H)||_F from below by c||H||_F, the oracle choice A=S works. Estimating S to operator accuracy alone incurs up to a √n loss by naive duality against H. The algorithm needs to control the displayed inequality or an equivalent certificate.

The spectrum with k−1 ones and one exp(−n²) positive value qualifies, so a complexity bound depending on the smallest positive value would need special justification. This example does not rule out a certificate ignoring a small group of directions. The case b=1 includes incomplete masks, even though the fully observed case alone is trivial.

2. For exact multiplicities m_j of distinct positive singular values and z zeros the orbit dimension is n(n−1)−z(z−1)−Σ m_j(m_j−1)/2 by the two independent zero-space stabilizers and one diagonal orthogonal stabilizer per positive block. Its leading normalized term agrees with 1−Σ ν({x})² for fixed separated blocks. Orthogonal matrices give threshold 1/2, and rank fraction 1/2 with all positive values equal gives 5/8, so both claims have nonempty parameter ranges. A purely atomless limit fails the strict hypothesis even at b=1. A limit concentrated at zero admits zero reconstruction by boundedness. Splitting an atom into nearby unequal values can raise finite orbit dimension, but collapsing values within δ changes squared Frobenius error divided by n by at most δ² under the same singular vectors. Thus dimension alone gives no contradiction. Such perturbations still change the data fed to an algorithm.

COVERAGE: Analytical dimension, ray, coordinate and limiting-law probes. No algorithm, stability under coalescence, uniform runtime, or data-based selection checked. For multiple limit points a uniform positive slack cannot simply be assumed. For example take b=1/2 and symmetrizations of positive-side laws placing mass 1/2 at zero and 1/2 at 1/j, adjusted by increasing the zero mass to approach the positive root of p²+(1−p)²/2=1/2 from above. The resulting laws have strictly positive slack tending to zero and converge to the unit atom at zero. They can be realized as limit points by repeating each j infinitely often and rounding multiplicities. A subsequence argument could still suffice.

DEPENDENCIES: Blanchi's theorem and its precise sampling and normalization conventions were unavailable for verification. No external facts checked against sources.

EXPOSURE: Revision 1 of exam/statement.md and installed cold-examiner/SKILL.md only, plus task instructions. No proof or reviews.

RESOURCES: Allocation 180 seconds wall and 2 local CPU seconds for shell file handling. One read, one report write and SHA-256 digest. No experiments, enumeration or external access. Shell CPU time unmetered.
