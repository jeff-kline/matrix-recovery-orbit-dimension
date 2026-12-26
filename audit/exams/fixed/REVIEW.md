STAGE: PROOF-AUDIT

VERDICT (one for each claim):
- Claim A (Theorem 4): VERIFIED, as a reduction. See CLAIM for the scope.
- Claim B (Theorem 25): VERIFIED, as a reduction.
- Claim C (Corollary 26): VERIFIED, as a reduction.
- Claim D (Lemma 42): VERIFIED.

No unsupported step was found in the excerpt. The verdicts for A, B and C do not cover three lemmas of the full draft whose proofs I was told not to examine.

CLAIM: the exact statement and scope that each verdict covers

- A, B, C: the statements of `statement.md`, under two sets of assumptions.
  1. Blanchi, Theorem 1.1, as quoted in `statement.md`. This is the assumption that the statement names.
  2. Lemmas 16, 17 and 38 of the full draft, as stated in the excerpt and in `COVERAGE.md`. The statement does not name these. Their proofs were not examined, by instruction.
  What I checked is that the claims follow from (1) and (2) by a complete argument. For the claims as worded in `statement.md`, which name only (1), the audit is therefore INCOMPLETE: the three lemmas carry the whole analysis of the iteration for random singular vectors, including the threshold.
- D: the statement of `statement.md` with no assumption beyond it. The sentence on Haar singular vectors uses Lemma 27 and Meckes, Theorem 5.17, both checked.
- "For every eps in (0,1)" is verified in this sense: the test set and the pilot sets are drawn once and do not depend on eps. See ERRATA 1.

EVIDENCE: by item of COVERAGE.md

Notation as in the excerpt. delta_n = mu_n/sqrt(n), l = ceil(log2 n), tau = eps/n^2.

**1. Definitions (Section 1, Section 7.1).**
- P_s and Q_s are the eigenprojections of XX^T and X^T X for s^2, and Psi_s = X Q_s/s for s > 0. So they depend only on X.
- Rows of P_s - (m_s/n)I have squared length P_ii(1 - 2a) + a^2 with a = m_s/n, which is at most 1; rows of Psi_s have squared length (P_s)_ii <= 1. Hence entries at most c/sqrt(n) give mu = c and C = c^2.
- Pi_{s} has blocks (1/2)P_s, (1/2)Q_s, (1/2)Psi_s and rank m_s; Pi_{0} has blocks P_0, Q_0 and rank 2z. So (31) bounds the entries of (6) by 2 mu_n/sqrt(n). Conversely, under Theorem 4 the dilation has at most 1 + 2L/delta distinct eigenvalues (positive values lie in [delta, L], delta apart), each contributing at most mu_n/sqrt(n), which gives (31) with (1 + 2L/delta)mu_n.
- D_* = D when all values are counted: both equal n^2 - z^2 - (1/2)sum m_j^2 - (1/2)(n - z). In general D_* - D = (z^2 - z'^2) + (1/2) sum over uncounted of (m_j^2 + m_j) >= 0.
- Theorem 4 for fixed X is Theorem 25 with kappa = delta: every value is isolated, (32) is part of "evenly spread", and m >= D + delta n^2 = D_* + kappa n^2.
- Corollary 26: with only zero counted, D_* = N - (n-k)^2 = (a(2-a) + o(1))N, and kappa < min(c, b - a(2-a)) gives m >= D_* + kappa N for large n.

**2. Lemma 27 and the examples.**
- (31): E Pi_J = (rank/2n) I because E P_T = (|T|/n) I and E Psi_T = 0 for independent Haar U, V, also on each component. Entries are Lipschitz with constant at most 2. There are O(n^2) distinct projections and O(n^2) entries. Meckes 5.17 (products of SO and SO^-, tail exp(-(n-2)t^2/24L^2)) with t of order sqrt(log n/n) and a union bound.
- (32): invariance under the stabiliser of e_i makes the off-diagonal part of a row of P_s uniform in direction; a row of Psi_s is uniform by rotating V. For a uniform unit vector, sum x_j^4 = sum g_j^4/|g|^4, and a fourth-moment bound gives sum g_j^4 <= 6n with probability 1 - O(n^{-2}), so the sum is at most 8/n. Diagonal entries add O(log^2 n/n^2). Union over O(n) rows and at most 1 + L/kappa values.
- Hadamard: P_s = Q_s = I, Psi_s entries 1/sqrt(n), fourth powers sum to 1/n.
- Walsh: read at the source, [27] Appendix A. A_D = W Diag((-1)^{x^T D y}) for D = 0, I_t, C and A_inf = I. Differences of the finite indices are invertible over F_2 (C uses 2x2 blocks, hence t even), so summing over y forces one x and every entry of A_D A_D'^T has modulus 2^t/m = 1/sqrt(m). With U, V the stacked pairs over sqrt(2), X = UV^T is a partial isometry of rank r with entries 1/sqrt(2n); P_1 - I/2 vanishes on the diagonal blocks and has entries 1/sqrt(2n) elsewhere. D = n(n-1) - (n/2)(n/2-1) - (1/2)(n/2)(n/2-1) = (5/8)n^2 - n/4.
- The two violations: a diagonal +-1 matrix and its one-sign flip differ in one entry; diag(O, u e_1^T) has singular value one with multiplicity r+1, a sign of u can flip, and Q_1 = diag(I, e_1 e_1^T) has diagonal entries one against m/n near 1/2.

**3. Lemma 28.** On 2l^3 coordinates Pi_J - (rank/2n)I has norm at most 2l^3 mu_n/sqrt(n) = o(1/l), and rank/2n >= 1/(4l). So v^T Pi_J v >= (1/(4l) - o(1/l))|v|^2 >= |v|^2/l^2.

**4. Lemma 29.**
- Given Omega_0 and the Y_i, the test set is uniform among sets of its size outside Omega_0, because (Omega_0, Gamma') is a uniform pair of disjoint sets and the Y_i use only Omega_0 and independent choices. It misses l^3 marked positions with probability at most (1 - 1/l)^{l^3} <= e^{-l^2}; union over n matrices. The event does not involve eps.
- A survivor has |Y_i - X| <= 2 tau on the test set, hence at a marked position, hence at all unmarked positions. So (35) holds with |F| <= tau + 2n tau.
- X passes: Weyl gives r eigenvalues of D(X) + E within w = 4n tau of u. On ker E within their span, |D(X) - u| <= w, so the window projection P has rank at least r - 2l^3 >= n/(2l). Then |Ev| <= l|PEv| <= 2lw, so |(D(X) - u)v| <= (1 + 2l)w on an r-dimensional space, and (1 + 2l)w + tau <= 13 n l tau <= R.
- A survivor with a wrong spectrum cannot pass: some counted lambda has multiplicity >= cn (from z^2 + (1/2)sum m_j(m_j+1) >= kappa N and at most 1 + L/kappa counted values) and gap kappa in D(X), so the survivor from X has a cluster there, and a returned matrix has r eigenvalues within tau + R of lambda. Then tau + R + 3n tau <= 70 n l tau = w'. With P the eigenprojection, |Ev| <= l w' and kappa|(I-P)v| <= (1 + l)w', so |P - Q| = |(I-P)Q| = O(l^2/n) (equal ranks). Lemma 28 gives |Qv| >= |v|/(2l) on the range of E, so |E| <= 2l|EQ| <= 140 n l^3 tau, and the Frobenius distance is at most sqrt(n)(140 n l^3 + 3n) tau <= n^2 tau = eps for large n. All thresholds on n are uniform in eps.

**5. Section 7.5.**
- Passing to sub-subsequences is the standard argument. Dropping counted values with m_j = o(n) changes D_* by o(N), and b + q >= 1 + kappa survives in the limit.
- u_j in the middle of a limiting interval of length alpha_j > 0 gives (36).
- (38): in singular bases P_j H Q_j + Psi_j H^T Psi_j is twice the symmetric part of the (j,j) block and <Psi_j, H> is its trace. So B is the orthogonal projection onto the zero block plus the traceless symmetric parts, of rank z^2 + sum(m_j(m_j+1)/2 - 1) = q_n N - k.
- Lemma 30: Psi_{>j} + U_j Pi V_j^T is admissible in the definition of the r-norm and attains it at X. theta_j I + W_j has spectrum in [1/12, 11/12] and trace r - h_j, so it is a convex combination of projections of that rank (vertices of the hypersimplex). The nuclear-norm term is standard. The parts add to Xi + W because W = B(W).
- Lemma 31: W = Delta + B(H)/(8|B(H)|_F) has norm at most 1/4; <Xi - A + Delta, H> = 0 since H lives on I_*; <B(H), H> = |B(H)|_F^2; the quadratic term gives at least <X, H>/n^2.

**6. Section 7.6 and Lemma 32.**
- The algorithm's pilot set (binomial size, uniform in the uniform set Omega_0) has the Bernoulli law. The sizes of the four groups are multinomial and the groups are the first blocks of a uniform ordering of Omega_0, which reproduces the product law of (Gamma, chi_1, chi_2, chi_3) on the event that the total is at most |Omega_0|; this has probability tending to one since 1 - p(1-gamma)^3 < b. Then the complement of Omega_0 lies in I_*.
- Entries of B of order N: (P_j)_{ac}(Q_j)_{db}, products of two entries of Psi_j, and those divided by m_j. So B = (alpha_0^2 + (1/2)sum alpha_j^2) Id up to n^{-1/2+o(1)}, and this constant is r_0/N + O(1/n).
- Random subspace: P = B O E_r O^T B^T with O Haar in SO(r_0), r = floor((p+gamma)N) < r_0. Mean (r/r_0)B, Lipschitz constant 2, Meckes 5.17 in dimension r_0 of order n^2, union over N^2 entries. A fixed good subspace exists.
- Use of the assumed theorem, compared with its source: P deterministic of order N = n^2 (distinct integers); rank fraction tending to u = p + gamma in (0,1), also when q = 1; eta_N <= n^{-1/2+o(1)} = N^{-1/4+o(1)}, far below (log N)^{-1-eps}; S = I' uniform of size floor(vN), v = p + gamma/2 in (0,1), independent of P. Conclusion used: multiplicity of zero is (|S| - N q_N)_+ = 0 since v != u, and the least eigenvalue in (0,1) tends to (sqrt(u(1-v)) - sqrt(v(1-u)))^2 = (u-v)^2/(...)^2 >= gamma^2/16 > g. Almost sure convergence under any coupling gives probability tending to one. I is inside I' with high probability, compression does not lower the least eigenvalue, and B >= P.
- Orthogonal remark: B(H) = (H + XH^T X)/2 - <X,H>X/n has rank n(n+1)/2 - 1 and entries within n^{-1+o(1)} of Id/2. Jiang-Xu Theorem 4.1 asks for entries within C N^{-1/2+1/32768} and rank fraction tending into (0,1), and allows Bernoulli or uniform coordinate sets; these hold. Its proof was not read.

**7. Lemma 33.**
- The coefficient of Xi at s is e 1{s>0} + sum_j (1{s > a_j} + theta_j 1{s = a_j}). The a_j have distinct limits with no other value within kappa/2, and for e = 1 no positive value is below kappa, so a fixed continuous odd function matches it up to o(1). |f_*[X] - Xi|_op = max_s |f_*(s) - coefficient|.
- nu has atoms of mass alpha_0 at 0 and alpha_j/2 at +-lim a_j (portmanteau), so sum nu({x})^2 >= alpha_0^2 + (1/2)sum alpha_j^2 = q > p. Lemma 17 gives r with rho_r(v) > (p+q)/2 at each v > 0. The filter (26) satisfies (25): <G - L/rho, G> -> v - v = 0 and the squared error tends to v(1/rho - 1). The factor p(1 - pbar)/((1-p)pbar) is below one.
- Use of Lemma 16: for the Haar matrix with the same singular values, |f_*[Z_T] - f_*[X]|^2 is a combination of alternating traces, so its limit is the reference value at v_T, which tends to zero with v_T. For nu = delta_0 this is the case T = 0.
- Use of Lemma 38: the limit is a polynomial in the filter coefficients, so rational coefficients keep it below eta^2/16.
- Use of Lemma 42: h = coefficient of Xi has h(0) = 0, values in [0, k+1] and is monotone. The same t_n serves X and the Haar matrix, where the average row length squared is at most eta^2/4.

**8. Lemma 34.**
- q_n = alpha_0^2 + (1/2)sum alpha_j^2 + (1/2n)sum alpha_j, so the multiples of H leave -(sum alpha_j/(2 q_n))(I/n)H.
- Count: zero block 3 terms, each j at most 1/2(alpha_j + alpha_j + 1) + 1/2 <= 2, plus the I/n term: sum|c_l| <= (2k + 3.5)/q_n <= M/4.
- Squared small matrices have row and column sums at most 1 (norm at most 1) and rows and columns of length at most sqrt(C/n). In T'_l T'_l' H each side holds one factor from each map. If both sides hold a small factor, the entry is at most (C/n)|H|_op <= Ca/n. If both small factors are on one side, their product has entries at most C/n and a column sum of H gives Ca/n.
- Trace terms: norm at most 1 in both norms, entries n^{-2+o(1)}; W <= 2W' + 2V and the three mixed terms are a n^{-3+o(1)}. Constant 5C(M/4)^4 <= CM^4.

**9. Lemma 35.**
- (40): symmetrise (Jensen), |zeta - zeta'| <= 1/gamma, contraction to signs/gamma, Jensen with E|g| = sqrt(2/pi); sqrt(pi/2)/gamma <= K.
- Source check, [2]: Corollary 2.2 is stated for non-self-adjoint A_i and gives E|X| <= |X_free| + C (v sigma)^{1/2}(log d)^{3/4}; Lemma 2.5 gives |X_free| <= |sum A*A|^{1/2} + |sum AA*|^{1/2} <= 2s. Here v^2 = |Cov| is the weak variance (at most 2n^{-c} after dilation), d is polynomial in n, and rectangular matrices are padded (Remark 2.6). So the mean is 2s + o(1).
- Lipschitz constant n^{-c/2}, Gaussian concentration above 9s/4, then (40) with (x - 5Ks/2)_+ and Markov.

**10. Lemma 36.**
- Induction: at a position still missing after round t, zeta_t = 1, so r_{t-1} + Delta_t = r_t there.
- Independence used: round 1 is independent of Gamma (which fixes r_0, A, F_iota and the event (39)); round 2 is independent of (Gamma, round 1), used for E_2, for |r_2|_max and for the wide matrix; round 3 is independent of the rest, used for Delta_3.
- Bounds: |E_1| <= 3K eta; |Delta_1| <= 6KM eta; |r_1|_rc <= 3KM eta; |E_2| <= 9K^2 M eta; |Delta_2| <= 18K^2M^2 eta. Hoeffding with sum of squared coefficients at most M^2|r_{t-1}|_max^2.
- (41): the Gram matrix of the F_iota is G_0^{-1} <= 1/g; for unit x, x^T(sum F F^T)x = sum_b sum_iota <F_iota, x e_b^T>^2 <= n/g.
- (42): the squared Frobenius norm of K_iota is the entry of W^2(r_0∘r_0), at most CM^4 eta^2/n; |K_iota|_op <= n^{-1+o(1)}; exponential moment through (40) gives failure probability exp(-n^{1-o(1)}) for each of N positions.
- Wide matrix: one variance is sum Sigma_ii F F^T <= (25/16)CK^2M^4 eta^2/g, the other and the weak variance are at most |Sigma|_op/g = n^{-1+o(1)}. So |F|_op <= (15/4)sqrt(C)K^2M^2 eta/sqrt(g), and |Delta_3| <= (45/4)sqrt(C)K^3M^2 eta/sqrt(g).
- Sum: 6KM eta and 18K^2M^2 eta are below (6/4) and (18/4) times sqrt(C)K^3M^2 eta/sqrt(g) because sqrt(C) >= 4, K >= 2, g < 1. Total (69/4)/150 = 69/600 < 1/8.

**11. Section 7.10.**
- Uniformity: near-worst (X, m) for each n, then the sub-subsequence argument.
- The chosen description is fixed along the subsequence, so it is among the first n. It is not skipped: the binomial number is below |Omega_0| since beta < b, and |A|_F <= (k + 1 + eta)sqrt(n).
- Random singular vectors: condition on (U, V), which are independent of Omega.
- Computation: f is Lipschitz with constant O(log n)sqrt(n); the minimizer is within 4n^4 of Y_0; L varies by O(n^6) there. Bubeck 2.4 at the source: for t >= 2d^2 log(R/r) the gap is at most (2BR/r)exp(-t/2d^2), with d <= N and R = r. Strong convexity 1/n^2 turns a gap tau^2/(2n^2) into distance tau. Degrees and T are O(log n) for the first n descriptions.

**12. Appendix D (Lemma 42).**
- Edges: tail sums over s' >= s are twice the blocks of Pi_[s,inf) - (rank/2n)I, so at most 2 delta_n; Abel summation bounds the edge by (|g(s_1)| + TV) 2 delta_n for any number of distinct values, and J = {0} handles s = 0.
- The class M is closed under products (edges have bounded norm) and under diagonal parts (trace times I is the edge with constant coefficient).
- Expansion: Z_{i+1} = X + (P_Gamma/beta - 1)(X - f_i[Z_i]) puts a mark on the two ends of a sub-path; these have different types.
- A repeated bit: the mean of the bits is beta to the number of distinct marked positions, constant on a division.
- (i) lowers the number of edges; (ii) lowers classes plus edges; so they end.
- Means: a terminal cycle has every non-root class of size >= 2 and no equal neighbours, so l >= 2v - 1 and the bound is n^{v-1} delta_n^l <= n^{-1/2+o(1)}. Checked against T = 0 by hand (t_n = |X|_F^2/(beta n)).
- Variances: the covariance of the bits vanishes unless a marked position is shared, so a column-type class meets both cycles; it has two vertices and survives both operations, so neither cycle shrinks to one edge; the root counts twice; l >= 2v and the bound is n^{-1+o(1)}. For E Y_ab^2, l >= 2(v-2) + 2.
- (46): E(x + y zeta)^{2r} <= (x^2 + C y^2)^r by AM-GM on odd terms; triangle inequality in L^r; induction on bits with E F^2 = E F_0^2 + E F_1^2.
- Union bound over n^2 + 2n events of probability n^{-3}.
- t_n is a sum of normalized traces of edges, which depend on S, h, beta and the polynomials only.

COVERAGE:
- Checked line by line: all of `tex/definitions.tex`, `tex/convex.tex`, `tex/fixed.tex`, and Section 5 of `tex/iteration.tex` as far as it is used ((24)-(27) and the statements of Lemmas 16 and 17).
- `excerpt.pdf`: converted to text and compared with the TeX for theorem numbers, equation numbers (24)-(46) and the main constants. Not read page by page as an image.
- Only read: [27] Section 2 (Lemma 3 and its proof), to compare with Appendix D, which is self-contained. [25]: headings of Sections 4 and 6 only; the proof credits them and does not rely on them.
- Not reached, by instruction: the proofs of Lemmas 16, 17 and 38, and the proof of Blanchi's theorem.
- Not reached otherwise: the proof of Jiang-Xu Theorem 4.1 (used only in a remark).

DEPENDENCIES:
- Confirmed at the source, statement and hypotheses:
  - [2] Bandeira, Boedihardjo, van Handel, arXiv:2108.06312v2, Corollary 2.2 and Lemma 2.5.
  - [5] Bubeck, arXiv:1405.4980v2, Theorem 2.4.
  - [31] Meckes, Theorem 5.17 (author's copy).
  - [4] Blanchi, Hexagon 2612.06537v1, Theorem 1.1: the quotation in `statement.md` matches the source, including the O(1) in |S|, distinct integers, and no independence across N.
  - [20] Jiang-Xu, Theorem 4.1: statement and hypotheses only.
  - [27] Appendix A: the construction was re-derived.
- Not confirmed:
  - The truth of [4, Theorem 1.1]. Its own page and first page state that the text is primarily AI-generated and that no human has reviewed the mathematics.
  - Lemmas 16, 17, 38 of the full draft.
  - He et al. and Troiani et al., cited in Section 5.2 around Lemma 17, were not looked up.

ERRATA:

Wrong or imprecise text:
1. Theorems 4 and 25, "for every eps in (0,1)" on one event. This needs the test set of Step 1 and the pilot sets of Step 2 to be drawn independently of eps (the same draws for all eps). With fresh draws for each eps the statement holds for each eps but not simultaneously. Correction: say in Section 7.2 that the random choices do not depend on eps.
2. `statement.md`, "Claims A, B and C assume the following theorem": the proof also rests on Lemmas 16, 17 and 38, which are not in the excerpt (38) or not proved in it (16, 17). Correction: name them among the assumptions of the examined statement.
3. Corollary 26 and Claim C do not name mu_n and C for (31) and (32). Correction: "with numbers mu_n = n^{o(1)} and a constant C".
4. Lemma 34, proof: the list of small matrices should include the transposes of the Psi_j, since H -> Psi_j H^T Psi_j is written as F H^T G^T with G = Psi_j^T. Rows and columns are both covered by (32), so nothing changes.
5. Lemma 27, proof: the statement that the mean of Pi_J is a multiple of the identity on each component needs n >= 3. Harmless.

Optional improvements:
- Lemma 32: the limit is at least gamma^2/4, since the denominator is at most one. The stated gamma^2/16 is correct.
- Section 7.1: the converse bound holds with a smaller constant, since each of the two non-zero eigenvalues per singular value contributes mu_n/(2 sqrt(n)).
- Lemma 29: one sentence that the probability bound is for sampling without replacement, where prod(1 - t/(G - i)) <= (1 - 1/l)^{l^3}.
- Section 7.6: say that the remaining bits of chi_t (on the pilot set and on positions revealed earlier) are drawn independently to complete the coupling; Lemma 36 uses zeta_2 at every position.

EXPOSURE:
- Files: everything in this folder. In `proof/sources`, [27] Section 2 and Appendix A in full, [25] headings.
- Public sources fetched with curl and converted with pdftotext: arXiv 2108.06312v2, arXiv 1405.4980v2, the Meckes book, the Hexagon page and PDF of 2612.06537v1 (page 1-2 only), the Jiang-Xu main.tex (Section 4 statement only). No text from the exam files was sent anywhere; only the URLs in `SOURCES.md` were requested.
- No subagents, no memory files, no other folders, no Python, no simulation, no web search.
- No earlier knowledge of the claim, of [4], [20], [25] or [27].
- Stage 1 disclosure repeated: I saw the file names in `proof/` before `INITIAL.md` was saved, through SHA256SUMS.

RESOURCES: Claude Fable 5.2 (claude-fable-5-2); effort setting not visible to me; about 20 minutes of wall time for this stage, 40 minutes in all.
