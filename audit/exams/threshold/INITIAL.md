STAGE: INITIAL

VERDICT (one for each claim):
- Claim A: NOT-BROKEN
- Claim B: NOT-BROKEN
- Claim C (C1, C2, C3): NOT-BROKEN
- Claim D (D1, D2, D3): NOT-BROKEN
- Claim E: NOT-BROKEN
- Claim F: NOT-BROKEN (F2 I could prove myself; F1 not broken)

No counterexample, missing hypothesis or contradiction was found. Being unable to
break a claim is not a proof of it. The pressure points that Stage 2 must test are
listed under COVERAGE.

EVIDENCE (probes and results; all on paper unless marked)

P1. Dimension count against d(nu). For S with exact multiplicities k_x (x > 0) and k_0,
dim O_S = n(n-1) - sum_x k_x(k_x-1)/2 - k_0(k_0-1), and
d(nu_n) = 1 - sum_x k_x^2/(2n^2) - k_0^2/n^2. These agree to o(N). The count of
non-negligible lambda_j in Claim C gives the same number:
(1/2)[sum_{x>0} mu({x})^2 + mu({0})^2] + (1/2) mu({0})^2 of the pairs are degenerate,
which equals sum_x nu({x})^2 (mu = law of s_i, nu = its symmetrisation). Consistent.
Rank a*n with spread nonzero singular values gives d = 1-(1-a)^2 = a(2-a), matching D3.

P2. Atoms that exist only in the limit (s_i = 1 + i*delta_n/n, delta_n -> 0): nu has
atoms, O_S has full dimension n(n-1). A, B stay consistent because the error norm is
|.|_2 and |U S V^T - U S' V^T|_2 = |S - S'|_2 -> 0; the data change is covered by the
h_n clause of Claim A (E h_n <= about |S-S'|_2^2). Below threshold the fibre in the
Q = U V^T direction stays large for every fixed V. No contradiction.

P3. Degenerate ends. nu = delta_0 (d = 0, b = 0, m = 0 allowed): |X|_2 -> 0, trivial.
d = 1, b = 1, m = N - o(N): filling with zeros has error^2 = O((N-m)/N) -> 0.
m = N in C1: M = Phi(eps) - Phi(h), the entropy of an h-ball in the orbit. m = 0: M =
Phi(eps). M >= 0 always. All consistent.

P4. Threshold b = d(nu) with m/N -> b from below. Toy model (ball of a dN-dimensional
subspace cut by a random subspace of codimension (d - delta)N): the fibre through a
typical point has squared radius about (delta/d) n, so the error is O(sqrt(delta)) -> 0.
For S = I the linearised map A -> P_Omega(XA) has smallest singular value about delta
(edge of the law of two free projections), so the implicit function theorem only shows
that the fibre reaches distance about delta; it does not bound it. Consistent, not
settled.

P5. Two-scale test of the "top m" rule in C1. S = diag(1 (n/2 times), delta (n/2
times)), eps << delta << 1, exact data. lambda-counts: 5N/8 of order 1, N/8 of order
delta, N/4 zero. Direct count of the fibre: for b < 5/8, (5/8 - b)N directions at scale
1 and N/8 at scale delta; for 5/8 < b < 3/4, (3/4 - b)N directions at scale delta
(X_1 is pinned to O(delta), leaving 3N/4 unknowns at scale delta against m equations).
Both agree with M(eps,0) = Phi(eps) - Phi_m(eps).

P6. Normalisation of Phi. vol O(n) in the Frobenius metric has log = -(n^2/4) log n +
O(n^2); a ball of radius eps sqrt(n) in dimension n^2/2 has log-volume
(n^2/2) log eps - (n^2/4) log n + O(n^2); ratio (n^2/2) log(1/eps) + O(n^2). For an
orbit of dimension D' the correction to Phi is (D'/2) log(N/D') = O(N) (rank-one orbit:
Phi overstates by n log n, still O(N)). So "Phi(eps) + O(N)" in C3 is consistent,
including for very fast eps_n.

P7. C2 from C1. [Phi(eps) - Phi_m(eps)]/(N log(1/eps)) -> max(0, d - b) in the iterated
limit by dominated convergence; no finiteness of logarithmic energy of nu is needed.

P8. Count conditions for entry sampling. Rank a*n completion: b r c <= a(r + c - a) on
[a,1]^2 holds when b <= a(2-a) (bilinear, check corners). O(n): rows R with |R| = rn
carry at most n^2(r - r^2/2) dimensions, and b r <= r - r^2/2 for b <= 1/2. No
sub-block is over-observed below threshold, so no structural redundancy was found.

P9. Unknown S and L in A/D1. The union of orbits over S adds at most n dimensions.
A second matrix Z(Omega, data) of rank a*n with a(2-a) = b consistent with the data
exists generically, but it depends on Omega, so it is not an instance of the model; no
contradiction with a per-sequence average-case claim.

P10. Robust clause (h_n). An allowed change can have unbounded |.|_2 norm with entries
no larger than honest ones: change m/K_n entries by K_n/sqrt(n), K_n -> infinity
slowly; then h_n <= 1/K_n but the squared |.|_2 norm of the change is b K_n. So any
algorithm that is merely continuous in Frobenius norm, or that clips at a level growing
with n, fails; truncation of residuals at the absolute scale 1/sqrt(n) is needed. This
is a requirement on the proof, not a refutation. I also tried to couple two clean
instances X_1, X_2 with X_1 - X_2 h-small but |X_1 - X_2|_2 >= c (which would refute the
clause at b = 1): impossible, because n X_ij^2 has bounded second moment (about 3 s^4)
for Haar singular vectors, so the energy on any vanishing fraction of entries vanishes.
The shift X + cI (n changed entries, h_n = 1/n) is not a valid second truth.

P11. F2, own proof. Let k = floor(delta n/2), W' Haar in O(k) independent, and replace
the revealed entries in the first k rows by those of diag(W', I) X. By left invariance
diag(W',I)X is independent of W', so X_top = W^T T with W Haar, independent of the
corrupted data, and T the top k rows of the new matrix. For any A,
||A - W^T T||_F^2 = ||A||^2 + ||T||^2 - 2 tr(W^T T A^T), and tr(W^T M) has variance
||M||_F^2/k <= L^2 ||A||_F^2/k, so the error is >= ||T||^2 - O_p(L^2 t^2/k) with
||T||^2 about k s^2. Hence |Xhat - X|_2^2 >= (delta/2) s^2 (1 - o(1)) >= delta s^2/8.
The number of changed entries is hypergeometric with mean <= delta m/2. F2 holds.

P12. F1 against F2 and B: h_n <= delta permits erasing delta*m entries, so F1 at b = d
needs the best achievable error at rate b' < d to tend to 0 as b' -> d. Same question
as P4. Consistent, not settled.

P13. Claim E, analytic. With omega(x) = x - v G_{p_v}(x) = u + i y (y = pi v p_v),
pi_x(dt) = v nu(dt)/|omega(x) - t|^2 is a probability measure on the support (Biane),
E[X | Z = x] = mean of pi_x, and
    (4 pi^2 v/3) int p_v^3 = 1 - (1/v) int Var_{pi_x}(t) p_v(x) dx,
so E is the statement mmse(v) <= v d(nu). Writing
K(s,t) = (v/2)(s-t)^2 int p_v dx/(|omega-s|^2 |omega-t|^2),
LHS - sum_x nu({x})^2 = double integral over s != t of (1 - K(s,t)) nu(ds) nu(dt).
K(s,t) <= 1 is false pointwise (a heavy atom between two light ones gives K > 1), so the
inequality is a statement about the average only.
 - Small v, finitely many atoms t_k, weights w_k, gaps D_kl: I get
   LHS = sum_k w_k^2 + v sum_{k != l} w_k^2 w_l / D_kl^2 + o(v), by two independent
   routes (direct expansion of int p^3; expansion of K, where the extra term cancels by
   1/((b-a)(c-a)) + 1/((a-b)(c-b)) + 1/((a-c)(b-c)) = 0). The first-order term is
   positive.
 - Atom of mass w in a weak flat background of density c: the correction to
   (4 pi^2 v/3) int (p^3 - c^3) is + (16/3) c w^{3/2} v^{1/2} > 0.
 - Large v: free Cramer-Rao gives LHS >= v/(v + s^2) -> 1; for two atoms +-a this
   already gives LHS >= 1/2 when v >= a^2. Free Stam gives LHS <= 1. delta_0: equality.
 - Small-rank limit (mass a/2 at +-c, 1-a at 0, a -> 0), from the spiked model:
   mmse/v = a(2 - v/c^2) for v < c^2 and a c^2/v for v > c^2, to first order in a,
   against d = 2a - (3/2)a^2. Agrees with the first-order formula (a v/c^2).
 - The classical analogue is false (for a discrete scalar X, t J(X + sqrt(t) Z) < 1 =
   1 - d), so E cannot follow from a soft information argument; it needs free structure.
P14. Claim E, point evaluations by quadrature (numpy, the interpreter of a virtual environment -c;
Biane parametrisation, 4e5 grid points; mass check 1 - 1e-6; semicircle check 1.0000):
   two atoms +-1 (RHS 0.5):  v = 0.02 -> 0.501253 (first-order 0.501250);
                             v = 0.5 -> 0.533507;  v = 0.9 -> 0.564892
   0.9 at 0, 0.05 at +-1 (RHS 0.815): v = 0.05 -> 0.819309 (first-order 0.819278);
                             v = 0.3 -> 0.842028
All five satisfy the inequality strictly. This is five points, not a search.
P15. Claim E, second part. Stein's identity for a singular-value function f(Z) gives
<G, f(Z)> -> v double integral of (f(x)-f(y))/(x-y) p_v p_v with the symmetrised law
(the two kernels (f(x)-f(y))/(x-y) and (f(x)+f(y))/(x+y) combine to
(x f(x) - y f(y))/(x^2 - y^2)), so the projection norm tends to v^2 ||P J||^2 with
J = 2 pi H p_v odd and bounded-support; odd polynomials are dense. Consistent; G is
bi-invariant so X need not have Haar vectors.
P16. Link between E and A/D1. For a row-orthogonal measurement of rate b, the
VAMP-type recursion contracts at noise level tau iff mmse(tau)/tau < b. By P13 this
is 1 - LHS(tau) < d(nu) <= b for all tau > 0, so E removes any "hard phase" in that
recursion, including at b = d. This explains the shape of the claims; it proves
nothing about entry sampling, where the mask is not rotationally invariant in R^N.

COVERAGE
Tried: dimension and atom bookkeeping; limits m = 0, m = N, nu = delta_0, d = 1;
limit-only atoms; threshold approached from below; two-scale and low-rank spectra
for C1; volume normalisation for C3; count conditions for redundancy; ambiguity from
unknown S and L; adversaries with small h_n but large energy; coupling of two valid
instances; F2 by a symmetry argument; E by expansion, bounds and five point values.
Not checked, and to be tested in Stage 2:
 (a) Any proof that state evolution or a substitute holds for entry sampling (Claim A),
     where only O(n) x O(n) invariance is available.
 (b) How one algorithm that knows neither S, L, b nor rates gets error -> 0: the number
     of iterations must grow, and a data-driven stopping rule (e.g. held-out entries)
     can be attacked by an adversary who sees the algorithm's random choices and whose
     budget h_n -> 0 may exceed any held-out fraction.
 (c) The threshold case b = d(nu) in A, D1, D3, F1 (contraction factor tends to 1).
 (d) Claim E for general nu at moderate v (only expansions, bounds and five points).
 (e) Small-ball / volume estimates behind B, C1 (both directions, exact data h = 0,
     arbitrary eps_n), C3's uniform O(N), and genericity of the Kronecker-structured
     minors of P_Omega (U x V).
 (f) Strong converse (probability -> 0) in B, C1, D2.
 (g) Uniformity over the class in D3 (subsequence argument at the threshold).

DEPENDENCIES
Used from memory, not checked at a source in this stage: Biane's description of the
free convolution with a semicircle law (subordination, int nu(dt)/|omega - t|^2 = 1/v
on the support); free Fisher information Phi* = (4 pi^2/3) int p^3 and int (Hp)^2 p =
(1/3) int p^3; free Cramer-Rao and Stam inequalities; Szarek-type covering numbers of
O(n); outlier/overlap formulas for a rank-one perturbation of a square Gaussian
matrix; free convolution of symmetrised singular-value laws for square bi-invariant
sums; spectrum of a product of two free projections. Voiculescu's free entropy
dimension of one variable, 1 - sum of squared atoms, is the same number as 1 - d(nu)
up to the symmetrisation; recalled, not verified.

EXPOSURE
Files read: START.md, statement.md. proof/ not opened. No other folder, no memory
file, no web search, no subagent. Tool use: one inline numpy quadrature (P14), run
with the interpreter of a virtual environment -c, no file written. No earlier knowledge of this
claim or of a paper stating it; general background in free probability, AMP/VAMP
state evolution and matrix completion was used.

RESOURCES
Model: Claude Fable 5.2 (claude-fable-5-2), effort setting low-to-medium (30),
roughly 40 minutes of reasoning, single session.
