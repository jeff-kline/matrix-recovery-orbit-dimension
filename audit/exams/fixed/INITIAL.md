STAGE: INITIAL

VERDICT (one for each claim):
- Claim A: NOT-BROKEN
- Claim B: NOT-BROKEN
- Claim C: NOT-BROKEN
- Claim D: NOT-BROKEN

No counterexample and no contradiction was found. None of the four claims was proved here either. "NOT-BROKEN" means only that the probes below came out consistent.

EVIDENCE: the probes and their results. All were done by hand.

Notation: K is the number of distinct singular values, H = 𝒟(X) is the dilation, Pi_s its eigenprojection, E = X' - X, F = 𝒟(E), tau = ||E||_op.

1. Dimension counts.
   - D is the dimension of the orbit {U S V^T}: dim O(n)xO(n) = n(n-1), and the stabiliser of S is prod_j O(m_j) x O(z) x O(z), of dimension (1/2) sum m_j(m_j-1) + z(z-1). Checked for rank r with simple positive values: D = 2nr - r^2 - r.
   - D_* is the dimension of the set of matrices that have each counted value with its multiplicity (values known): a positive value of multiplicity m costs m(m+1)/2 (corank m of the symmetric matrix X^T X - s^2 I), zero costs z'^2.
   - If every singular value is counted, D_* = D exactly: both equal n^2 - z^2 - (1/2) sum m_j^2 - (1/2)(n - z), using sum m_j = n - z.
   - The values themselves are unknown to the algorithm; that adds at most K <= L/delta + 1 (or L/kappa + 1) parameters, which the margin delta n^2 absorbs.

2. Consistency of the claims with each other.
   - Evenly spread with (C, mu_n) and delta-separation imply (31) with mu'_n = (2L/delta + 3) mu_n and (32) with the same C, because Pi_{+-s} - (m_s/2n) I has blocks (1/2)(P_s - (m_s/n)I), +-(1/2)Psi_s, (1/2)(Q_s - (m_s/n)I), and at most 2K+1 eigenvalues of H lie in an interval. So the fixed-matrix part of Claim A is a case of Claim B with every value counted, and the thresholds agree (item 1).
   - Claim C is Claim B with only zero counted: D_* = n^2 - (n-k)^2 = 2nk - k^2, and D_*/n^2 -> a(2-a).
   - Counting fewer values only raises D_*, so the claim for a smaller counted set follows from the claim for a larger one. With nothing counted, D_* = n^2 and Claim B is empty, as it should be.

3. Two fixed matrices that the data cannot tell apart. If X and X' both satisfy the hypotheses and differ only on a set that Omega misses with probability bounded below, the same algorithm cannot return both, and the claim is refuted. Result: no such pair exists for large n, in any of the classes of A, B, C or across them.
   - (31) (or evenly spread with bounded K) gives |X_ij| <= 2L mu_n/sqrt(n) by summation by parts over the spectrum. So E supported in a k x k' rectangle with k, k' <= n^{1/2 - c} has tau -> 0.
   - By Weyl and the separation, an exact isolated cluster of X of multiplicity m >= c n at s reappears in X' as m values within tau of s. If they are all equal (to s'), then Pi F Pi' = (s'-s) Pi Pi', so ||Pi F Pi - (s'-s)Pi|| = O(tau^2/kappa); rank(Pi F Pi) <= 2 max(k,k') < m forces |s'-s| = O(tau^2/kappa), hence ||Pi F Pi|| = O(tau^2/kappa). But testing with Pi(x;0), Pi(0;y), x and y the top singular vectors of E, gives ||Pi F Pi|| >= (m/2n) tau (1 - o(1)), since the diagonal blocks of Pi restricted to the rectangle are (m/2n) I up to k mu_n/sqrt(n). So tau >= c' kappa m/n, which contradicts tau -> 0.
   - If they are not all equal, X' has at most 2 max(k,k') stray eigenvalues lambda near s. Writing an eigenvector as psi = (s - lambda)^{-1} Pi w + (regular part) w with w = F psi supported on the rectangle's coordinates W gives ||psi_W||^2/||psi||^2 ~ m/(2n), bounded below. That contradicts (31) for the single point lambda in X'. In Claim C the strays are excluded directly, because positive singular values of X' are at least c'.
   - A big exact cluster always exists: by pigeonhole in Claim A; in Claim B because m <= n^2 forces z'^2 + (1/2) sum m'_j(m'_j+1) >= kappa n^2; in Claim C zero has multiplicity about (1-a)n.
   - Exact special case checked: X = sO, X' = X + t e_i e_j^T. The two non-trivial singular values satisfy sigma_1 sigma_2 = s|s + tc| and sigma_1^2 + sigma_2^2 = 2s^2 + 2stc + t^2 with c = O_ij. All n values equal only if t = 0 or c^2 = 1.

4. Discrete families (Hadamard and weighing matrices, scaled). These satisfy Claim A with one singular value (P_s - I = 0, Psi_s = O flat), so Claim A asserts completion of every Hadamard matrix from a random (1/2 + delta) share of its entries.
   - Two distinct Hadamard matrices differ in at least n entries (a non-zero combination of k rows has support at least n/k), so no pair is confused with probability bounded below.
   - Counting: at most 2^{n^2/2} Hadamard matrices, and a pair that agrees on a share gamma of the entries agrees on Omega with probability about gamma^{bn^2}. With gamma about 1/2 the expected number of collisions is 2^{n^2(1/2 - b)}, which tends to zero exactly when b > 1/2 = D/n^2. The threshold is consistent. For weighing matrices a first-moment count makes the family far too thin to collide.

5. Block-diagonal matrices X = diag(Y_1, Y_2).
   - If the blocks have equal rank share and equal spectra, (31) holds (cross entries are zero). The tangent space splits into four blocks, each with the same count a(2-a), so the threshold is unchanged. The iteration of Claim D decouples into two half-size copies with the same limit. Consistent.
   - If the blocks have different rank shares or different spectra, recovery would need the larger of two thresholds, or the spectral projections are localised. Both are excluded by the diagonal part of (31) for J = {0} or J = {s}. So the diagonal condition is needed and is present.

6. Vectors at the edge of the spreading condition. For a simple singular value, (31) allows |u_i| up to n^{-1/4+o(1)}, so X = s u v^T may live on a sqrt(n) x sqrt(n) block with entries s/sqrt(n). This satisfies (31) and (32) for zero, is still determined by a share b of its entries, and gives incoherence about mu_n sqrt(n)/r, for which standard results already cover a = 0.

7. Degenerate cases. X = 0 (D = 0, all data zero). m = n^2. k = 0 in Claim C. Rank one (D = 2n - 2). z = 1 with a zero in the null vector: X + t e_i e_j^T keeps rank n-1 for all t, but then either the claim is empty (D_* = n^2 - 1) or a big counted cluster breaks it by item 3. None gives a counterexample.

8. The assumed theorem (not examined, only checked for sanity).
   - The edge (sqrt(q(1-p)) -+ sqrt(p(1-q)))^2 equals p + q - 2pq -+ 2 sqrt(pq(1-p)(1-q)), the free value for two projections. The multiplicities are the generic dimensions of ker P ∩ R^S and ran P ∩ R^S.
   - The rate (log N)^{-1-eps} is exactly what excludes the obvious obstruction: a unit vector of ran P with support k forces eta >= (1-q)/k, and such vectors hurt only if k <~ log N. A direct sum of flat blocks of size (log N)^{2+2eps} is consistent with it.
   - Use in A-C: with P the projection on the tangent space, S the complement of Omega, p = 1 - m/n^2, q = D/n^2: p + q <= 1 - delta, the multiplicity of one is max(0, D - m) = 0, and the top eigenvalue stays below one. The entries of this projection are of size mu_n/sqrt(n) off the diagonal and (z^2 + (1/2) sum m^2)/n^2 on it, so eta is far below the required rate.

9. Claim D, cases done by hand.
   - T = 0, f_* = id, h = 0: row length^2 = sum_j xi_ij X_ij^2/beta^2, mean (XX^T)_ii/beta = ||X||_F^2/(beta n) + O(mu_n/sqrt(n)) by (31), variance at most ||X||_max^2 (XX^T)_ii. So t_n = ||X||_F^2/(beta n). Entries at most 2L mu_n/(beta sqrt(n)).
   - T = 0, h(s) = s: Y = (xi/beta - 1)∘X, t_n = ((1-beta)/beta)||X||_F^2/n.
   - T = 0, f_* cubic: reduces to the spectral law of X + W with W of variance profile proportional to X_ij^2. With flat diagonal resolvent entries (from (31)) the self-energy is scalar, so the law depends on S only. Terms with an entry repeated three or more times are O(n^{o(1)}) against n.
   - T = 1, f_0 = id: Z_1 is a multiple of Z_0. T = 1, f_0 cubic: the row sums reduce to sum_j X_ij^2, sum_j X_ij A_ij, sum_j A_ij^2 with A a spectral function of Z_0; no quartic sums at leading order.
   - Block profile test: O with blocks Theta_ab A_a B_b^T has a doubly stochastic but non-flat entry profile and satisfies (31). The row sums that enter are still spectral, so no dependence on Theta at leading order.
   - Rows and columns must share t_n (both sum to ||Y||_F^2). Consistent.

10. Wording that is imprecise but does not break a claim.
   - Claim A: "for every eps" inside one event needs the algorithm's random bits to be shared across eps.
   - Claim C does not name mu_n or C for (31) and (32), and does not say whether convergence is uniform.
   - "Polynomial time" is not said to be uniform in L, delta, C; with "a long list of candidate programs" it can only be a bound for n large, depending on the constants.
   - The assumed theorem needs q in (0,1), q_N convergent and |S| = pN + O(1). Claims A-C allow D/n^2 -> 0 (low rank), non-convergent m/n^2 and m/n^2 -> 1. This needs a monotonicity or padding argument in the proof.

COVERAGE:
- Tried: dimension counts; mutual consistency of A, B, C; two-point ambiguity with small support (argument complete for rectangles of side n^{1/2-c}); discrete families; block structure; edge-of-spreading vectors; degenerate ranks and sizes; sanity of the assumed theorem; Claim D for T = 0 and two T = 1 cases.
- Not checked:
  - Global uniqueness of the completion at the counting threshold for every fixed X. Only the local statement follows from the assumed theorem. I found no obstruction, and none is implied by failing to prove it.
  - Whether any polynomial-time method reaches the neighbourhood of X at the threshold. Nothing in the statement can be tested on this point without the proof.
  - How the algorithm, told no constants, selects the right candidate.
  - Claim D for general T (only heuristic moment counting beyond T = 1).
  - Two-point ambiguity for differences with large support (it would need a fixed family rich in exact agreements; only discrete families were examined).
- No computation was run.

DEPENDENCIES:
- Blanchi, Hexagon 2612.06537v1, Theorem 1.1: not verified, and not looked up. I do not know this paper. Sanity checks in item 8 only.
- Standard facts used in the probes (Weyl, Davis-Kahan, interlacing for finite-rank perturbations, free compression edges): from memory, not looked up.

EXPOSURE:
- Read: START.md, statement.md.
- SHA256SUMS was printed in full while checking hashes, so I saw the file names inside proof/ (COVERAGE.md, SOURCES.md, excerpt.pdf, two PDFs under sources/ whose names contain "kline-matrix-completion" and "kline-strongly-incoherent", and tex files named convex, definitions, excerpt, fixed, iteration, references). No file in proof/ was opened. The name "convex.tex" is a hint about the method that I did not have from the statement.
- No memory files, no other folders, no subagents, no web search, no Python.
- No earlier knowledge of this claim or of the cited paper.

RESOURCES: Claude Fable 5.2 (claude-fable-5-2); effort setting not visible to me; about 20 minutes of wall time, all reasoning on paper.
