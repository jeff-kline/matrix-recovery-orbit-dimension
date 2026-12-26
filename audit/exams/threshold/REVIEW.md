STAGE: PROOF-AUDIT

VERDICT (one for each claim)
- Claim A (Theorem 1(a)): VERIFIED, conditional on Lemma 16, which COVERAGE.md excludes.
- Claim B (Theorem 1(b)): VERIFIED, conditional on Lemma 9, which COVERAGE.md excludes.
- Claim C (Theorem 11, Theorem 2, Corollary 12): VERIFIED, conditional on Lemma 9.
- Claim D: D1 (Theorem 5(a)) VERIFIED; D2 (Theorem 5(b)) VERIFIED conditional on Lemma 9;
  D3 (Corollary 24) VERIFIED on the same conditions.
- Claim E (Lemma 17 with Lemma 37): VERIFIED, with no excluded lemma.
- Claim F: F1 (Proposition 21) VERIFIED conditional on Lemma 16; F2 (Proposition 22)
  VERIFIED, with no excluded lemma.
No GAP and no REFUTED. Errata are minor and listed below.

CLAIM (scope of each verdict)
The statements are those of statement.md; the excerpt's theorems match them (Theorem 1 =
A, B; Theorems 11, 2 and Corollary 12 = C1, C2, C3; Theorem 5 and Corollary 24 = D;
Lemma 17 = E; Propositions 21, 22 = F). "Conditional on Lemma 9 / Lemma 16" means: I
took the statement of that lemma as printed in the excerpt, checked that each use
satisfies its hypotheses and uses only its conclusion, and did not see or check its
proof. For Claim A this matters: the whole probabilistic content for entry sampling
(that one reused mask acts like fresh Gaussian noise) is Lemma 16; what I verified is
the reduction of Theorem 1(a) to Lemma 16 and Lemma 17. "Polynomial time" is verified
for an enumeration of programs by description length (see ERRATA 1).

EVIDENCE (by item of COVERAGE.md)

1. Lemma 6. dF(UA,VB) = U(AS - SB)V^T since B^T = -B. With unit skew matrices
(e_i e_j^T - e_j e_i^T)/sqrt2 the (i,j),(j,i) block is (1/sqrt2)[[s_j,-s_i],[-s_i,s_j]],
symmetric with eigenvalues (s_j -+ s_i)/sqrt2; diagonal outputs vanish; so the D_0 =
n(n-1) singular values are the list (1), at every point by invariance. Orbit of a compact
group: manifold of dimension rank dF. Zero speeds: z(z-1)/2 sums and z(z-1)/2 +
(1/2) sum m_j(m_j-1) differences, giving (2). Limit law: the law of pairs (s_i,s_j)
tends to mu x mu, the maps are continuous, the n zeros and the diagonal cost O(1/n).
Mass of kappa at 0 is (1/2)P(s=t) + (1/2)P(s=t=0) = mu({0})^2 + (1/2) sum_{x>0}
mu({x})^2 = sum_x nu({x})^2. Checked; agrees with my Stage 1 count P1.

2. Lemma 7.
(12): first-column map O(j) -> S^{j-1}; a horizontal skew A has only first row and
column, ||A||_F^2 = 2|a|^2 against |Ae_1| = |a|, so singular values 1/sqrt2, fibres
isometric to O(j-1), coarea factor 2^{(j-1)/2}|S^{j-1}|. log|S^{j-1}| = -(j/2) log j +
O(j), sum_j j log(n/j) = O(N), hence log vol O(n) = -(n(n+1)/4) log n + O(N) and
log vol G = -(D_0/2) log n + O(N) (the difference n log n is O(N)). Agrees with my
independent Stage 1 computation P6.
(13): (I+A)c(A) = I - A and c(B)(I+B) = I - B, so the left side is (I-A)S(I+B) -
(I+A)S(I-B) = 2SB - 2AS. Exact.
Chart: derivative H -> -2(I+A)^{-1}H(I+A)^{-1}; on ||A||_op <= 1 its singular values lie
in [2/||I+A||^2, 2] = [1,2], so the Jacobian is in [1, 2^{D_0}].
(8): coordinates x_j ~ N(0, c^2 w_j^2/n), w_j = min(1, t/lambda_j). E||T||_F^2 =
sum lambda_j^2 c^2 w_j^2/n <= c^2 D_0 t^2/n, so ||T||_F <= t sqrt(n)/2 fails with
probability <= 4c^2. A bilinear form a^T A b has variance <= c^2/n; nets and a Gaussian
tail give ||A||_op, ||B||_op <= 1. By (13), ||c(A)S - Sc(B)||_F <= 2||T||_F. Maximal
density (n/(2 pi c^2))^{D_0/2} prod 1/w_j = C^N n^{D_0/2} 2^{Phi(t)}; so the good set has
Lebesgue measure >= C^{-N} n^{-D_0/2} 2^{-Phi(t)}, the chart does not shrink volume, and
division by (12) cancels n^{-D_0/2}.
(10): balls of radius t/2 round a maximal t-separated set are disjoint, each of mass >=
C^{-N} 2^{-Phi(t/2)}, and Phi(t/2) <= Phi(t) + N.
(9): 9^{2N} operator-norm balls of radius 1/4 centred in G (packing in the unit ball).
Relative factors within 1/2 of I have Cayley coordinates of norm tan(theta/2) with
sin(theta/2) <= 1/4, i.e. <= 0.26 < 1/3. Then ||c(A)S - Sc(B)||_F <= 2t sqrt n and by (13)
||T||_F <= (1/2)(10/9) 2t sqrt n. With ||A||_F^2 + ||B||_F^2 <= 2n/9 this gives
sum x_j^2/w_j^2 <= Cn. Ellipsoid volume (2 pi e C n/D_0)^{D_0/2} prod w_j =
C^N n^{-D_0/2} 2^{-Phi(t)}; powers of n cancel against (12).
(11): packing of the enlarged ellipsoid at radius a sqrt n gives C^N prod max(1, w_j/a);
I checked the three cases lambda_j <= t (factor u/t), t < lambda_j <= u (u/lambda_j),
lambda_j > u (1) against (u/t) 2^{-l_t + l_u}. c is 2-Lipschitz globally.
All constants are C^N; every power of n cancels.

3. Lemma 8, any R with orthonormal rows. R maps a ball of radius u sqrt n onto a ball
of the same radius in R^m; (3u/t)^m small balls cover it. With u = max(t, lambda_m):
if lambda_m <= t then Phi(t) = Phi_m(t); if lambda_m > t then 2^{Phi(u)}(u/t)^m =
prod_{j<=m} lambda_j/t = 2^{Phi_m(t)}. Volume of an m-ball of radius c t sqrt n is
C^m t^m n^{-m/2}(N/m)^{m/2} <= C^N n^{-m/2} t^m. A ball of radius t sqrt n meets <= C^N
cubes of side t/sqrt n (diameter <= t sqrt n). Checked.

4. Lemma 10, both kinds of data. P = (U x V) P_0 (U x V)^T. Entry data: row and column
sign changes kill off-diagonal means; permutations and trace give diagonal mean r/N; a
degree-two monomial misses some row when n > 2, so the mean is the same on each
component; |P_e(U,V) - P_e(U',V')| <= 2||U x V - U' x V'||_op <= 2 sqrt2 dist. Meckes
Theorem 5.17 (read at the source: products of SO, SO^- with the L2-sum of
Hilbert-Schmidt metrics, tail exp(-(n-2)t^2/24L^2)) and a union over N^2 entries and
four components give deviation O(sqrt(log n/n)) = O(N^{-1/5}). Lemma 9 is then applied
conditionally on (U,V) with rank r = k+p, k uniformly chosen ordered indices independent
of P, and r - k = p >= delta N: hypotheses met, conclusion det(R_k P R_k^T) >=
(delta/2)^k. Haar data: R_k P R_k^T is the leading block of H P H^T, whose law is
permutation invariant, so the first k coordinates are as good as random ones; same
concentration on O(N). Cauchy-Binet: dF dF^T >= W diag(lambda_1^2..lambda_r^2) W^T,
det(R_k W Lambda^2 W^T R_k^T) = sum_I det((R_k W)_I)^2 prod_{I} lambda^2 >=
prod_{j=p+1}^{p+k} lambda_j^2 det(R_k P R_k^T). Checked.

5. Section 3.2. In an orthonormal tangent basis ending in a basis of ker df the matrix
of d(f, pi_I) is block triangular, |det| = J_k |minor_I(K)|, and sum_I minor_I^2 = 1 with
each |minor| <= 1, so J_k <= sum_I |det d(f,pi_I)|. System: n(n+1) orthogonality
equations + k observations + l coordinates = 2n^2 unknowns, degrees <= 2; at a regular
point the full Jacobian is invertible, so the point is an isolated nonsingular complex
solution and Bezout gives <= 2^{2N}. Area formula, 2^{2N} sets I, Fubini and (12) give
(16). (17): k = min(m,(r_t - p)_+) meets the hypotheses of Lemma 10; ball volume
C^N n^{-k/2} t^k; v(y) <= C^N n^{-l/2} since G lies in a ball of radius sqrt(2n); the
powers n^{D_0/2 - k/2 - l/2} cancel; product prod_{j<=k} t/lambda_{j+p}; I checked the
three cases (k = m; k = r_t - p < m; k = 0) that it is within p log2(Lambda/t) of
Phi_m(t). l >= p >= 1 whenever k > 0, so no zero-dimensional volume occurs.

6. Section 3.3. If at most m+p speeds exceed eps then M(eps,0) <= p log2(Lambda/eps)
and the bound is trivial. Otherwise u = lambda_{m+p} > eps, k = m; prod_{j=p+1}^{m+p}
lambda_j = u^m 2^{Phi(u) - Phi_p(u)}; Lemma 8 at t = u; (11) at t = eps (needs eps <= 1,
eps <= u <= Lambda: holds); projected balls have volume C^N n^{-l/2}(eps/u)^l; powers
of n: D_0/2 - m/2 - l/2 = 0; (u/eps)^{D_0}(eps/u)^l = (u/eps)^m. Using l_eps(lambda_j) =
l_u(lambda_j) + log2(u/eps) for j <= m, the exponent equals -M(eps,0) +
sum_{j=m+1}^{m+p} l_u(lambda_j) + Phi_p(u) <= -M(eps,0) + 2p log2(Lambda/eps). The o(1)
is P(E^c) from Lemmas 9 and 10 and depends only on delta. (19): for h >= eps, at most
C^N 2^{Phi_m(h)} data values (Lemma 8), the union list and (9) give K C^N 2^{-M(eps,h)};
for h < eps, M(eps,h) = M(eps,0) and rounded data are a function of exact data. Checked.

7. Theorem 11. Net of size C^N 2^{Phi(eps)} from (10) at eps/2. (17) with centres Rc and
c_1 = 3, one event E for all centres: E[1_E Z] <= C_delta^N 2^{M + p log2(Lambda/t)};
with delta < eta/16 and N = o(T), Markov gives Z <= 2^{M + eta T/2}. A point of F_h is
within eps/2 of a net point with ||Rc - RX|| <= (h + eps/2) sqrt n <= 3t sqrt n. Code:
the right net point passes the test for every change of norm <= h sqrt n; every other
survivor has ||Rc - RX|| <= (2h + eps/2) sqrt n <= 3t sqrt n and is counted by Z; the
event "no other point counted by Z has the same label" does not involve the change, so
changes chosen after the labels are covered. (b): 2^sigma outputs form a list; (19).
Lower bound of (15): the compact set {Z in O_S : RZ in the closed cell of v} lies in
F_h and contains X; "some point uncovered" is the projection of a closed set along a
compact factor, hence closed in (R,v); the first covering tuple is a measurable list;
(19) at radius 2 eps costs C^N. Code independent of S: rounding moves X by <= eps/8,
speeds by <= eps, Phi'(eps/4) <= Phi(eps) + 3N, and (17) allows arbitrary centres.
Checked.

8. Section 3.5. Top-m sum = min_x {m x + sum (a_j - x)_+} (equality at x = a_m);
uniform convergence in x; l_t/log2(1/t) -> 1_{(0,inf)} boundedly, so the limits are
d(nu) and min(b, d(nu)); (20) follows. Theorem 2: diagonal choice of n_i contradicts
Theorem 11(a),(b) along (n_i, eps_i); the theorem applies along subsequences. Theorem
1(b): delta = (d-b)/9 < 1/8, 2p log2(Lambda/eps) is about (2/9)(d-b) T, leaving more
than (1/2)(d-b) T; then eps is decreased so that this exceeds (1 + log2 C_delta)N.
Gaussian data: B = (BB^T)^{1/2} R with R uniform on the Stiefel manifold and
independent of BB^T; (B, BX) is a bijective image of (BB^T, R, RX); BB^T acts as extra
seed; inf over the orbit <= Haar average. Checked.

9. Corollary 12. A ball of radius eps meets <= (8 pi e)^{N/2} cells; (10) and (9) give
H(W) = Phi(eps) + O(N). High-probability cells form a list of length 2^{M - eta T}; (19).
Conversely the number of cells meeting the compact set is a function of Y, at most
C^N Z with high probability; low-probability cells then carry mass <= C^N 2^{-eta T/2}.
H(W|Y) <= log(support size), and O(T) on the exceptional event; lower bound from
-log P >= 0. The mutual information follows from independence of R and W. Checked.

10. Lemma 17 and Lemma 37.
(44): I re-derived it by Gaussian integration by parts: the derivative of Z(Z^T Z)^{j-1}
in a Z-factor gives tr((ZZ^T)^i) tr((Z^T Z)^{j-1-i}); a Z^T-factor gives a single trace,
of lower order. It equals v double-integral of (x^{2j-1} - y^{2j-1})/(x-y).
Fixed-point equation for the dilation: g = (1/n) sum (z - vg)/((z-vg)^2 - s_i^2) =
integral of nu_n(dt)/(z - vg - t). Agrees with [8], Proposition 2.1.
Identity: partial_s x_h = 1 + v integral of (h^2 - (s-t)^2)/((s-t)^2+h^2)^2 = 1 - vK -
vh partial_h K (checked term by term). At the ends of a component of E_h, y = h, so psi
= x_h there. Layer cake: (pi v)^3 int p^3 = 3 int h^2 |psi(E_h)| dh. Region inside
dist^2 + h^2 < v; integrand bounded by 3v + h^2: Fubini. Boundary term h^3 f: zero at
h = y(s) (f = 0) and at 0 (h^3 K <= h). Result 6 double-integral of h^2 f_+, constant
8/(pi v^2). Test nu = delta_0: polar coordinates give pi v^2/8, total 1 = v/sigma^2 for
the semicircle. Atom: (pi/2)(v^2 w^2/4) = pi v^2 w^2/8, contribution w^2.
Inequality: (sum u_i - 1)_+ >= sum (u_i - 1)_+ for u_i >= 0, dropping the rest of nu.
Strictness: on the half-disc of an atom of mass w < 1, vK - 1 - sum_all (u_i - 1)_+ >=
g := vK_rest - sum_{i other} (u_i - 1)_+ > 0 pointwise, and g does not depend on the
finite set of atoms kept, so the gap survives the supremum. Finitely many atoms: strict.
delta_0: equality. The first-order excess from this formula, v w_i^2 sum_l w_l/D_il^2,
is exactly the term I found in Stage 1 (P13), and my five quadrature values (P14)
agree.
Limit in q: 2v int f H p = v double-integral of divided differences (antisymmetrise);
H is in L^3, p bounded with compact support, so H is in L^2(p); odd polynomials are
dense in the odd part; H is odd because nu is symmetric. Contour integral of G^3:
Im(H - i pi p)^3 = -3 pi H^2 p + pi^3 p^3, so 3 int H^2 p = pi^2 int p^3 and
4v^2 int H^2 p / v = (4 pi^2 v/3) int p^3. Checked.

11. Sections 5.3 and 5.4.
Recursion: error multipliers 1 and -(1-beta)/beta, mean 0, variance omega^2. Filter
(26): <G, L_q> -> v rho_q, so <f[Z] - X, G> -> 0 and |f[Z]-X|^2 -> v(1/rho_q - 1);
factor < 1 iff rho_q > 1 - beta (algebra checked; with q = 1 the filter is 0 and the
recursion is stationary, as it should be).
Lemma 18: one scaled entry is sqrt n u_i^T(S v_j), asymptotically N(0, ||S v_j||^2) with
||S v_j||^2 -> s^2; different rows give independence; second-moment argument. Clipping:
|clip(x) - clip(x')| <= 2A min(1, |x - x'|) for A >= 1, so |P_Omega(T_A Y - T_A X)|_2^2
<= 4A^2 (m/N) h_n: deterministic. (|g|-A)_+ <= g^2/A gives sqrt3 s^2/A. P(|N(0,1)| <=
1/2) < 0.4 gives 2 median |g| >= s.
Lemma 19: the split has exactly the conditional law of independent sampling given the
sizes, and fits in Omega with probability 1 - o(1) (margin n^{7/4} against deviation n);
programs are Lipschitz maps of the pilot data with a constant independent of n, Gamma
and A (divided differences); so |C - C^0| <= Lip 2A sqrt(h_n), whatever the adversary
knows. Validation: mean tau |C^0 - T_A X|^2 because C^0 = T_A X on Gamma; variance <=
16 A^4/(tau n^2); the received validation values change the radius by <=
tau^{-1/2}(|C - C^0| + 2A sqrt(h_n)). Hence r >= |C^0 - T_A X| + 2 s^2/A + o(1) >=
|C - X| + o(1).
Lemma 20: case ((1-b)/b) s^2 < e/2: T = 0, C = P_Gamma T_A Y, |C^0 - T_A X|^2 <=
(1-beta) s^2 < e; covers s = 0 and b = 1. Otherwise s > 0, nu != delta_0, Lemma 17 is
strict on the compact I, rho_q increase and are continuous (rational functions of v
through moments), so one q has a margin on I; v_0 lies in I for beta near b; the
variances fall by a fixed factor until below e/2. Order of constants: u, e, I, q, beta,
the filters and T, K_i, rational coefficients, tau < (b-beta)/(1-beta), then A, and the
Lipschitz constant does not depend on A. Argument clipping costs o(1) at the ideal
input by the moment bound (1/n) sum_{sigma > K} sigma^{2a} <= R^{2a}(R/K)^{2c}; this
uses only the trace limits that Lemma 16 states. The program is among the first n and
passes the size test for large n because beta + (1-beta) tau < b = lim m/N; this holds
at b = d(nu) and when m/N approaches b from below.
Theorem 1(a): after projection on ball j the iterate is within 2 r_j + zeta_j of X; a
later projection onto a convex set adds at most zeta_i; programs after j are projected
first and cannot matter. b = 0: nu = delta_0, |X| -> 0, and the final ball has radius
s-hat -> 0, or the output is 0 when m < n. b = 1: T = 0 program.
Dependence on the algorithm's random choices: every effect of the changes is bounded
deterministically by h_n through clipping at the absolute scale 1/sqrt n; independence
is used only for clean data. This answers my Stage 1 concerns (b), (c) and P10: the
validation fraction tau of a program is fixed, so a budget h_n -> 0 cannot buy it.
Lemma 16 is used with Gamma Bernoulli(beta), U, V Haar and independent of Gamma, fixed
odd polynomials satisfying (25): exactly its hypotheses.

12. Proposition 21: for h_n <= delta all quantities for programs 1..j move by at most
c sqrt(delta) plus the shift of the median, which is bracketed by the clean quantiles at
1/2 -+ 2 sqrt(delta) moved by delta^{1/4}; the bound is uniform over rules. The second
part (several limit laws) is not needed for statement.md; I checked it: min{1, n(Y -
X*)^2} <= 2 min{1, n(Y-X)^2} + 2n(X - X*)^2 gives the stated corruption relative to X*.
Proposition 22: with D a diagonal sign matrix on the first k rows, X = D X' with D
independent of X' and of the data (which depend on rows > k and Omega only). For each
row |xhat - x'|^2 + |xhat + x'|^2 >= 2|x'|^2. Mean of the bad-sign sum >= (1/2)(k/n)s^2
= delta s^2/4, variance <= k L^4/(4n^2). My own Stage 1 proof (P11) used a Haar
rotation of the rows instead; both work.

13. Section 6. Z_i = X + omega W Q_i checked; W^2 has eigenvalues (1-beta)/beta and
beta/(1-beta). Reference process: g_i = sum c_ij G_j is exactly Gaussian with variance
sum_j c_ij^2/n = lim |q_i|^2/n = v_i/(omega^2 n). q_{i+1} is a function of (X, g_i);
its pairing with g_i vanishes by (25) and with the regression remainders by conditional
variance; fresh G_j are independent. Exposure: for a projection, Px = kappa x -
sqrt(kappa(1-kappa)) w forces Pw = -sqrt(kappa(1-kappa)) x + (1-kappa) w (from P^2 = P);
the plane is invariant and the rest is uniform of the remaining rank; W x =
[(1 - kappa/beta) x + (sqrt(kappa(1-kappa))/beta) w]/omega -> w as kappa -> beta. a_j is
a function of X and G_1..G_{j-1}, so G_j is fresh when its direction is exposed and P
is marginally uniform. Induction with Lipschitz clipped filters. This follows [25],
Lemma 2.9, which I read. Theorem 5(a): the change of T_A y_0 has norm <=
2A sqrt(h_n) sqrt n; given the pilot rows the scaled validation residuals are i.i.d.
N(0, |C^0 - X|^2); the changes have small truncated mean square, so the median gives
r = 1.349 |C^0 - X| + o(1), which is valid; data clipping costs beta E(|g|-A)_+^2.
Corollary 24: nu({0}) >= limsup nu_n({0}) >= 1 - a (closed set), so d(nu) <= a(2-a);
uniformity by taking a nearly worst matrix at each n and a convergent subsequence;
converse from Theorem 5(b) with spread singular values. Checked.

COVERAGE
Checked line by line, from the TeX: results.tex, geometry.tex, bits.tex, algorithm.tex,
gaussian.tex, gaussian-theorem.tex, denoising.tex; all thirteen items above. The PDF
was not read page by page: I compared its extracted text with the TeX (same theorem and
equation numbers (1)-(29), (44); no vocabulary outside the TeX and the bibliography) and
confirmed SHA256SUMS.
Only read: the remarks around the theorems, the comparison with [He], [Tr], [RG],
[Lepski], and references.tex (not opened beyond the cited keys).
Not reached, by instruction: the proofs of Lemma 9 (Appendix A) and Lemma 16 (Appendix
C); they are not in the excerpt. Not reached otherwise: the proofs of Lemmas 2.2-2.7 of
[25], which the parts used here do not need.

DEPENDENCIES
Confirmed at the source:
- [8] arXiv:1006.3684, Section 2.2 (pp. 8-10 of the arXiv file): Proposition 2.1 and
  (2.1)-(2.2) give g(z) = g_nu(z - sigma^2 g(z)); Theorem 2.1 gives the homeomorphism
  Psi and p(Psi(u)) = v(u)/(pi sigma^2), for every probability measure nu. Used as cited.
- [31] Meckes, Theorem 5.17: products of SO(n), SO^-(n), ... with the L2-sum of
  Hilbert-Schmidt metrics, P[F >= EF + t] <= exp(-(n-2)t^2/24L^2). Hypotheses match the
  use in Lemma 10 (component by component, n >= 3).
- [25] Lemma 2.8: the statement is about that paper's typed algebra and its string
  calculus. What the excerpt uses is the first paragraph of its proof (integration by
  parts against the same Gaussian matrix, opposite orientation cuts the trace, same
  orientation is O(1/n), factorisation by the Poincare inequality), which holds for any
  bounded deterministic matrices with convergent traces. I re-derived (44) directly, so
  nothing rests on the transfer. [25] Lemma 2.9 / Section 2.6: the coupling that Lemma
  23 follows; read and matched (sign convention differs, harmlessly).
Not confirmed: Lemma 9 and Lemma 16 (excluded); He et al. and Troiani et al. (context
only, no step rests on them); Wyner-Ziv (credit only).

ERRATA
Wrong or imprecise:
1. Section 5.3, Step 2 and the paragraph after Step 4. "A fixed computable order" does
   not give polynomial time: the cost of program j must be polynomial in j. Say
   "ordered by description length, with step counts and degrees given by the listed
   coefficients", and define "valid". The same applies to the algorithm of Section 6.
2. After Lemma 17: "If b >= d(nu) then rho(v) > 1 - b at every v > 0" is an equality
   when nu = delta_0 and b = 0. Add "unless nu = delta_0 and b = 0"; that case is
   handled separately in the proof of Theorem 1(a).
3. Appendix B.1: "[8, (2.1)]" is the definition of the subordination function; the
   fixed-point equation is Proposition 2.1 with (2.1), displayed as (2.2). SOURCES.md
   says pages 9 and 10; in the arXiv file the passage starts on page 8.
4. Lemma 7, proof of (8): the nets are over pairs of unit vectors, 81^n points, not 9^n.
5. Appendix B.1 and Lemma 23 cite [25, Lemma 2.8] for a general diagonal X; the lemma
   as stated there concerns a partial isometry and its projections. Cite "the proof of"
   it, or state the recursion for bounded deterministic matrices.
Optional improvements:
6. Lemma 37, strictness with infinitely many atoms: say that the pointwise gap on the
   half-disc does not depend on the finite set of atoms kept.
7. Section 3.2: note that l >= p >= 1 in both uses of (16), so no zero-dimensional
   volume arises.
8. Lemma 19: say explicitly that the split, given its sizes, has the law of independent
   sampling; "can be coupled" hides that this is exact.

EXPOSURE
Files: START.md, statement.md, proof/COVERAGE.md, proof/SOURCES.md, proof/tex/*.tex
(references.tex not read), proof/excerpt.pdf (text extraction only), SHA256SUMS,
proof/sources/kline-matrix-completion.pdf (Sections 2.1, part of 2.3, 2.5, 2.6, 2.7, by
text extraction). Public sources fetched with curl and piped to pdftotext, nothing
saved: arXiv:1006.3684 and Meckes's book (Theorems 5.16, 5.17). No other folder, no
memory file, no subagent, no web search. No text of these files was sent to any
service. Python: the single inline quadrature of Stage 1, none in Stage 2. No earlier
knowledge of this claim or draft.

RESOURCES
Model: Claude Fable 5.2 (claude-fable-5-2), effort setting 30 (low to medium), one
session. Wall time was not measured; the figure in INITIAL.md was an estimate.
