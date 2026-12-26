STAGE: PROOF-AUDIT

VERDICT (one for each claim):
- Claim A(a): VERIFIED
- Claim A(b): VERIFIED (two imprecisions in the proof of Lemma 13, both closed by one line each; see ERRATA 1, 2)
- Claim B: VERIFIED
- Claim C: VERIFIED

CLAIM: the statements of `statement.md`, as proved in the excerpt:
- A(a) = Theorem 3(a): for m < D, any Borel decoder of (S, Omega, revealed entries, independent seed)
  equals X with probability zero.
- A(b) = Theorem 3(b): for fixed delta > 0 and D + delta n^2 <= m <= n^2, P(X is the only point of O_S
  with its revealed entries) -> 1, with a bound that depends on n and delta only (so uniform in S).
- B = Lemma 9, with failure probability O_{C,c}(N^{-11/5}).
- C = last paragraph of Section 4, local uniqueness at H/sqrt n among orthogonal matrices.
"Verified" here means: I followed every step on paper and found each one justified, with the
repairs listed under ERRATA. It is one reader's single pass, without machine checking.

EVIDENCE (numbered as in COVERAGE.md)

1. Dimension of O_S and formula (2).
   dF(UA,VB) = UASV^T + US(VB)^T = U(AS - SB)V^T since B^T = -B. With A = a(e_i e_j^T - e_j e_i^T)/sqrt2
   and B = b(same)/sqrt2: T_ij = (a s_j - b s_i)/sqrt2, T_ji = (-a s_i + b s_j)/sqrt2, T_ii = 0. So the
   block is (1/sqrt2)[[s_j,-s_i],[-s_i,s_j]], symmetric with eigenvalues (s_j - s_i)/sqrt2 on (1,1)
   and (s_j + s_i)/sqrt2 on (1,-1). Blocks for different pairs act on orthogonal coordinates, and
   left/right multiplication by U, V is an isometry, so these are the singular values of dF at every
   point. Zero speeds: s_i + s_j = 0 for z(z-1)/2 pairs; s_i - s_j = 0 for those and for
   (1/2) sum m_j(m_j-1) pairs. D = n(n-1) - z(z-1) - (1/2) sum m_j(m_j-1). This matches the stabilizer
   count I did independently in Stage 1. Orbit of a compact Lie group under an analytic action is a
   compact embedded analytic submanifold of dimension rank dF (standard; not looked up).

2. Section 4.1.
   Law of X = normalized volume: both are G-invariant probability measures on a homogeneous space
   (G acts by Frobenius isometries). Maximal rank r <= m < D is attained off the zero set of an
   analytic function (sum of squares of r-minors), which is null on each component by [27] applied
   in charts. Constant rank theorem gives countably many charts where R_Omega is a function of r
   coordinates. For a Borel decoder f the set {x : f(R_Omega x) = x} is measurable and meets each
   fibre {first r coordinates fixed} in at most one point; D - r >= 1, so Fubini gives volume zero.
   Seed: condition and integrate. Complete.

3. Lemma 13.
   - Count. |Omega_Delta| >= m - 2n, d_Delta <= D, so (N_Delta - d_Delta) - |Omega_Delta^c|
     = |Omega_Delta| - d_Delta >= delta n^2 - 2n >= (delta/2) N_Delta for large n, for row deletion,
     column deletion and no deletion alike. This is the hypothesis r - k >= cN of Lemma 9 with
     r = N_Delta - d_Delta, k = |Omega_Delta^c|, c = delta/2. Given its size the missing set inside
     the remaining matrix is uniform and independent of Z. Checked.
   - Invariance. For O_1 = I_2 (+) O', Delta(O_1 M O_2^T) = O' Delta(M) O_2^T and
     T_{O_1 Z O_2^T} = O_1 T_Z O_2^T, so P(Z) is conjugated by O' (x) O_2. Checked.
   - Mean. Conjugating by a diagonal sign matrix flips the sign of an off-diagonal entry; conjugating
     by a permutation moves diagonal entries; so the mean is (tr P / N_Delta) on the diagonal and 0
     off it. Checked (see ERRATUM 1 for which sign changes are allowed).
   - Lipschitz constant. |f(g) - f(h)| <= |(g-h)^T e| + |(g-h)^T e'| and
     |(O'(x)O_2 - O~'(x)O~_2)^T (e_a (x) e_b)| <= |O'-O~'|_F + |O_2-O~_2|_F <= sqrt2 dist. So 2 sqrt2.
     Checked.
   - Concentration. [26, Thm 5.17] read at the source: products of SO(n_i), SO^-(n_i), SU, U, Sp with
     the L2-sum of Hilbert-Schmidt metrics, P[F >= EF + t] <= exp(-(n-2)t^2/(24 L^2)), n = min n_i.
     With L = 2 sqrt2, t = N_Delta^{-1/5} >= n^{-2/5}, min dimension n-2: exponent
     >= (n-4) n^{-4/5}/192, i.e. exp(-c n^{1/5}); two-sided and N_Delta^2 entries give the stated
     bound. Checked, with ERRATUM 1.
   - Lemma 9 then gives positive definiteness of the compression of P to the missing set, i.e. no
     nonzero vector of ker P = T_Delta(Z) is supported on missing positions, which is (20).
     Union over 1 + n(n-1) maps: O(n^2 (n^{-22/5} + n^4 e^{-c n^{1/5}})) -> 0. Checked.
   - Fixed Omega. rank(R_{Omega_Delta} Delta | T_Z) <= dim T_Delta(Z) <= d_Delta. The set where this
     rank equals d_Delta is open, and is either empty on a component or has null complement (analytic
     minors). On it (20) holds. If it is empty, (20) fails at almost every Z of that component, so
     such masks have probability at most (joint failure)/P(component). Checked, with ERRATUM 2.

4. Lemma 14.
   - If A^T A x = sigma^2 x then (G - sigma^2)x = B^T B x; applying the spectral projection onto E
     kills the left side, so (B P_E)^T Bx = 0; B|_E of rank two makes (B|_E)^T injective on R^2, so
     Bx = 0 and then Gx = sigma^2 x. Hence the sigma^2-eigenspace of A^T A is E cap ker B, dimension
     m_j - 2. B|_E = (2 x m_j block of U) sigma has rank two generically when m_j >= 2. Checked.
   - Zero: for z >= 2, A = U_{A,+} S_+ V_+^T with U_{A,+} of size (n-2) x (n-z), full column rank
     generically, so ker A = ker Z. For z = 1 this fails (ker A has dimension >= 2), and the lemma
     correctly does not use the kernel then. Checked.
   - W(A) is the orthogonal complement of mutually orthogonal spaces of dimensions (m_j - 2)_+ and
     z 1_{z>=2}; rows of B are orthogonal to E cap ker B and to ker Z. dim = w. Checked.
   - Bound. z 1_{z>=2} >= z(z-1)/n; for 3 <= m <= n, m(m-1)/(2n) <= (m-1)/2 <= m - 2; values of
     multiplicity two contribute 1/n each, at most n/2 of them. So
     z(z-1)/n + sum m_j(m_j-1)/(2n) <= z 1_{z>=2} + sum (m_j-2)_+ + 1/2, i.e. w <= D/n + 3/2.
     Spot checks: S = I (w = 2), distinct values (w = n <= n+1), rank one (w = 1). Checked.
   - Independence of coordinates. W(AO) = O^T W(A); the law of Z is right-invariant (on one component,
     under SO(n), which is still transitive on the Grassmannian), so W is uniform and any w fixed
     coordinates are a.s. injective on it. The condition is open where dim W = w, because the
     eigenspace dimension is always >= m_j - 2 on O_S and upper semicontinuous. Checked.

5. The two properties of Omega.
   - Rows/columns: hypergeometric with mean m/n >= D/n + delta n; P(count <= D/n + 2) <=
     exp(-2(delta n - 2)^2/n); union over 2n lines. Checked.
   - Rectangles: m >= delta n^2, so a Bernoulli(delta/2) sample fits inside Omega except with
     probability e^{-c n^2}, and adding uniform extra points gives a uniform m-set. For a matching
     (j_t, l_t) of the other rows and columns the triples {(i,l_t),(j_t,k),(j_t,l_t)} are pairwise
     disjoint, so the successes are Binomial(n-1, (delta/2)^3); P(fewer than two) is exponentially
     small; union over n^2 positions. Checked.
   - U: intersection of finitely many open sets with null complements (rank conditions of Lemma 13 for
     all Delta; rank-two, rank n-z and injectivity conditions of Lemma 14 for all pairs). Checked.

6. Lemma 15.
   - O_S \ U is H^D-null, R_Omega is Lipschitz, so the image is H^D-null. On the immersion set, cover by
     countably many open sets where R_Omega is bi-Lipschitz onto its image; the part of the preimage in
     each is a Lipschitz image of an H^D-null set. So a.e. X has no alternative outside U. Checked.
   - On U, R_Omega is an immersion ((20) with no deletion), so D revealed entries f_I are analytic
     coordinates on countably many patches. An alternative Y in a patch has f_I(Y) = f_I(X), so
     Y = psi(f_I(X)). g = psi o f_I is analytic on the open set f_I^{-1}(f_I(patch)), with values in the
     patch. R_Omega g - R_Omega is analytic there; on each of the countably many components of that
     open set it vanishes identically or on a null set. Outside the union of these null sets, every
     alternative comes with a neighborhood of X on which R_Omega g = R_Omega. Checked.

7. Section 4.5.
   - Nothing outside rows i, j moves: d/dtheta Y is tangent at Y(theta,phi) in U; its image under
     Delta has zero revealed entries because X(theta,phi) is constant in theta outside rows i, j; (20)
     gives Delta(dY/dtheta) = 0. Same for columns k, l with phi. Checked.
   - Row i: W(A_Y) depends on A_Y and S only, so it is constant in theta; row i has >= D/n + 2 >= w
     revealed entries and restriction to them is injective on W (condition in U), so
     row = L(revealed part) with L fixed in theta; the revealed part equals that of X(theta,phi),
     which is cos(theta) a + sin(theta) b. Same for column k in phi. Checked.
   - Joint form: f(theta,phi) = a(phi) cos theta + b(phi) sin theta, and f(theta_0, .) lies in
     span{cos, sin} for theta_0 = 0 and one more theta_0 with sin theta_0 != 0, hence a and b do.
     So Y_ik = u(theta)^T M' u(phi) on a product neighborhood of (0,0). Checked.
   - (21): equal Frobenius norms; positions outside rows i, j give a function of phi (for X and for
     Y); positions in rows i, j outside columns k, l give a function of theta; of the four corners,
     three are revealed and cancel. Checked.
   - Fourier: with a = alpha - i beta, b = gamma - i zeta (beta = (M_12+M_21)/2, zeta = (M_21-M_12)/2),
     f = Re(a e^{i(theta+phi)}) + Re(b e^{i(theta-phi)}),
     f^2 = |a|^2/2 + |b|^2/2 + Re(a^2 e^{2i(theta+phi)})/2 + Re(b^2 e^{2i(theta-phi)})/2
           + Re(ab e^{2i theta}) + Re(a conj(b) e^{2i phi}).
     Coefficients at (2,2), (2,-2) are a^2/4, b^2/4; the cross terms sit at (2,0), (0,2). The
     difference of the two squares is a trigonometric polynomial equal to p(theta) + q(phi) on a
     rectangle, so its second mixed difference vanishes there, its mixed derivative vanishes
     identically, and all coefficients with both frequencies nonzero vanish. Hence a' = +-a,
     b' = +-b. No differentiability of p, q is needed. Checked.
   - (22): Y_ik = alpha' + gamma' in {+-alpha +- gamma}; alpha + gamma = X_ik, alpha - gamma = -X_jl.
     Degenerate cases: a = 0 or b = 0 gives a' = 0 or b' = 0, and (22) still holds as a set
     statement; |X_ik| = |X_jl| only shrinks the set. Checked.
   - Two corners: (22) for (j,l) and (j',l') forces |Y_ik| = |X_ik| unless |X_jl| = |X_j'l'|.
     X_p^2 - X_p'^2 is not identically zero on a component: put a positive s at p by a signed
     permutation and, using n >= 3, choose the permutation so that p' is off the permuted diagonal;
     a row sign change reaches the other component. (For n = 2, S = I it is false: X_11^2 = X_22^2.)
     Checked.

8. Section 4.6.
   tr[(X^T X)^2] = sum over rows i, i' and columns a, b of X_ia X_ib X_i'a X_i'b. Terms with i = i' or
   a = b are products of squares. The others are rectangle products, multiplied by the rectangle's
   sign product under X -> H o X. So the difference is -8 times the sum of rectangle products over
   negative rectangles. Test point: s_1 > 0 and one more singular value in the block of a chosen
   negative rectangle, the rest on a permuted diagonal elsewhere, then the block rotated on both
   sides. The block R(theta) diag(s_1,s_2) R(phi)^T has four nonzero entries for generic angles, also
   when s_2 = 0. Every other row has at most one nonzero entry, so no other rectangle has four. The
   difference is nonzero there; a row sign change gives a point of the other component. So for each
   of the finitely many H with a negative rectangle the zero set is null. With all rectangles
   positive and three corners revealed, every missing sign is +1. Holds for every S != 0. Checked.
   Quantifiers: Omega fixed with the good properties (probability -> 1, bounds uniform in S); then all
   conditions on X are countably many null sets, independent of the alternative. Checked.

9. Appendix A.
   - Update: Q e_l has squared norm Q_ll; subtracting Q e_l e_l^T Q / Q_ll leaves a projection of rank
     one less with zero row and column l; Q_ll is the Schur complement, i.e. the ratio of consecutive
     minors. a = (r-N+j)/j, a' = (aj-1)/(j-1) = a - (1-a)/(j-1). a >= (r-k)/N >= c = 2 gamma and
     j >= N - k >= cN throughout. Checked.
   - Means: sum_l Q_il Q_lh / Q_ll = Q_ih/a - E_ih using Q^2 = Q, also for l = i, h (new value zero).
     sum_{l != i} w_i = -Q_ii/a + E_ii + Q_ii + 1 - a = (1 - 1/a) u_i + E_ii. Checked.
   - E: column sums sum_i |E_ih|^t <= ((E^T E)_hh)^{t/2}; sum_h of a convex function of the diagonal
     <= trace of the function; |Q Theta Q|_{S_t} <= |Theta|_{S_t}; |1/a - 1/Q_ll| = |u_l|/(a Q_ll)
     <= |u_l|/(2 gamma^2) before stopping; |u_l| <= 1 handles t = s > q. Checked.
   - (40). Linear terms: (q/j)[(1-1/a)Y + sum |u_i|^{q-1}|E_ii|] and (s/j)[-Z/a + sum |Q_ih|^{s-1}
     |E_ih|]; the first parts are <= 0, Young gives C(Y+Z)/j for the second. Deterministic part of
     w_i: |u_i|^{q-2} j^{-2} <= C j^{-1}(|u_i|^q + j^{-q/2}) (Young, exponents q/(q-2), q/2), summed
     over j indices: CY/j + C j^{-q/2}; and j * j^{-q} <= j^{-q/2}. Random part on the diagonal:
     |u_i|^{q-2} Q_il^4 <= C Q_il^2 (|u_i|^q + |Q_il|^q), sum_l Q_il^2 = Q_ii <= 1, q + 2 = s, and
     |Q_il|^{2q} <= |Q_il|^s. Off the diagonal: sum |Q_il Q_hl|^s <= 2Z since one factor is
     off-diagonal and sum_h |Q_hl|^s <= Q_ll <= 1; |Q_ih|^{s-2} Q_il^2 Q_hl^2 <= C(|Q_ih|^s +
     |Q_il|^s) Q_hl^2 for l != i, and for l = i the term is |Q_ih|^s Q_ii^2. All sums are O(Y+Z), then
     divided by j. Exponents used: t >= 2, s = q + 2, 2q >= s. Checked.
   - Keeping the old error at the deleted index only increases H', and the recursion is for the true
     H of the current matrix on the right side, so it iterates. Stopped process: trivial step.
   - Start: Y_0 <= N (C N^{-1/5})^q, Z_0 <= (C N^{-1/5})^{s-2} |P|_F^2 <= C N^{1-q/5}. Product of
     (1 + C_1/j) over at most N steps with j >= cN is <= e^{C_1/c}. Additive terms: N (cN)^{-q/2}.
     q = 16: E H_final = O(N^{-11/5}). Stopped implies H >= gamma^q; Markov. Not stopped implies every
     pivot > gamma = c/2. Checked.

10. Claim C.
   T_X O(n) = {XA : A skew}; projection onto it is M -> (M - X M^T X)/2, so the normal projection is
   M -> (M + X M^T X)/2 with entries (1/2)[delta_ik delta_jl + X_il X_kj]. For X = H/sqrt n the diagonal
   is 1/2 + 1/(2n) = rank/N exactly (rank n(n+1)/2, N = n^2) and off-diagonal entries have modulus
   1/(2n) = N^{-1/2}/2. Missing set: k <= (1/2 - delta) n^2, rank - k >= delta N. Lemma 9 (C = 1,
   c = delta) gives a positive definite compression on the missing positions except with probability
   O(n^{-22/5}); then no nonzero tangent vector vanishes on Omega, R_Omega is an immersion at X, and
   an immersion is injective near X. Checked. This agrees with the reduction I wrote in Stage 1.

COVERAGE:
- Checked line by line: Section 2.1 through formula (2) (item 1); Sections 4.1, 4.3, 4.4, 4.5, 4.6 and
  the last paragraph of Section 4; Lemma 9 and all of Appendix A.
- Only read: Section 4.2 (a sketch, not used); the limit statement of Lemma 6 (excluded by
  COVERAGE.md); the reference list.
- Not reached: nothing in COVERAGE.md. Displays (1) to (3) of the full draft were taken from the
  description in COVERAGE.md.
- `excerpt.pdf` was compared with the TeX by extracted text: section, lemma and equation numbers
  (6), (20), (21), (22), (40) agree. I did not compare the two texts word for word.

DEPENDENCIES:
- Confirmed at the source:
  [26] Meckes, Theorem 5.17 (author's copy, p. 159): hypotheses and constant as quoted in item 3.
       It covers SO(n) and SO^-(n), not O(n). See ERRATUM 1.
  [27] Mityagin, Proposition 0: a real analytic function on a connected open domain of R^d that is
       not identically zero has a null zero set. Used on connected analytic manifolds through charts
       and the identity theorem; that extension is standard and I did it myself.
  [4]  Blanchi: the page exists with the cited title. I read only its abstract. No result from it is
       used; Appendix A is self-contained.
- Not confirmed at a source, used as standard: orbits of compact Lie groups are embedded analytic
  submanifolds; constant rank theorem; Lipschitz images of H^D-null sets are H^D-null; diagonal
  convexity inequality sum f(A_hh) <= tr f(A); Schatten ideal property; uniqueness of the invariant
  probability measure on a homogeneous space.

ERRATA:
1. Lemma 13, concentration step (imprecise). "Two fresh Haar rotations" must be Haar on
   SO(n-2) x SO(n) (or one must condition on the four cosets), because [26, Thm 5.17] does not cover
   O(n): a function such as the indicator of SO(n) is 1/2-Lipschitz on O(n) and does not
   concentrate. The law of P is invariant under these rotations. The mean computation then needs
   sign changes of determinant one: flip row a together with a third row different from a and a'
   (needs n - 2 >= 3), or a column pair; and permutations with one sign changed. The theorem is
   one-sided, so apply it to F and -F. The conclusion is unchanged.
2. Lemma 13, last sentence (imprecise). "At most the joint failure probability" should read "at most
   the joint failure probability divided by the probability of a component", i.e. a factor 2 when
   z = 0 (two components of equal mass), and a further factor for the union over components. Still
   o(1).
3. Lemma 14, statement. The dimension of W(A) and the inclusion of the rows of B hold for generic Z,
   not for all Z; the proof says so but the sentence "It ... contains the rows of B, and it has
   dimension w" does not. The bound can be stated as w <= D/n + 3/2.
4. Section 4.5. beta and zeta are used but not defined: beta = (M_12 + M_21)/2,
   zeta = (M_21 - M_12)/2 with the stated senses of rotation.
5. Section 4.1. The decoder should be Borel measurable (jointly in the entries and the seed) for the
   event to be measurable; the statement says "measurable" only.
6. Appendix A, notation. Y, Z, H are also an alternative completion, a point of O_S, and the sign
   matrix / Hadamard matrix in Section 4.
7. Lemma 13, statement. "an open set of generic points" means an open set with null complement.
Optional improvements:
- In Section 4.5 say explicitly that the form u(theta)^T M' u(phi) follows from the two one-variable
  statements by evaluating at two values of theta.
- In Section 4.6 state the identity "difference = -8 times the sum of rectangle products over negative
  rectangles".
- In Appendix A note that the recursion is applied to the stopped process and that H on the right
  side is that of the current matrix without the frozen terms.
- The proof of Lemma 9 gives more than is stated when the flatness is better; with q = 16 the rate
  is limited by the starting value N^{1-q/5}.

EXPOSURE:
- Files read in this folder: START.md, statement.md, proof/COVERAGE.md, proof/SOURCES.md, proof/tex/*.tex
  (references.tex not read), proof/excerpt.pdf (through extracted text). SHA256SUMS was printed once.
- Outside sources fetched with curl into the session scratch folder: Meckes' book PDF, the arXiv
  abstract page and PDF of 1512.07276, the abstract page of hexagonmath.org/abs/2612.06537v1. No text
  from the examined files was sent to any service; only the three URLs from SOURCES.md were
  requested. No search engine was used.
- Tools: pdftotext for the three PDFs. No Python, no simulations, no subagents, no memory files.
- Earlier knowledge of this claim: none. The Blanchi abstract mentions that the entry bound at
  exponent one in log N can leave outliers; I had reached a compatible remark independently in
  Stage 1 (probe B6) before opening proof/.
- Scratch files written outside this folder: downloaded sources and extracted text under
  a temporary folder (meckes, mityagin, blanchi, excerpt).

RESOURCES: Claude Fable 5.2 (claude-fable-5-2); effort setting not visible to me; Stage 2 was one
reading pass with paper re-derivation of each step, on the order of 30-40 minutes of model time
(not measured).
