STAGE: INITIAL

VERDICT (one for each claim):
- Claim A: NOT-BROKEN
- Claim B: NOT-BROKEN

Neither verdict is a verification. No counterexample, contradiction, empty hypothesis set or
convention mismatch was found by the probes below. All probes are paper calculations at
leading order in n; the ones marked (heuristic) use power counting without error bounds.

Notation used below. c_{jk} = 1 - b_{jk}/beta, where b_{jk} is the indicator of (j,k) in Gamma;
E c = 0, E c^2 = omega^2, |c| <= max(1, omega^2). C = (c_{jk}), "o" is the entrywise product,
tau = n^{-1} tr. E_i = f_i[Z_i] - X, N_i = Z_i - X. The iteration is exactly

    N_0 = -C o X,      N_{i+1} = C o E_i.

EVIDENCE: (probes and results)

P1. Conventions.
 - f[Z] is well defined for odd polynomial f (it is a polynomial in Z, Z^T: sum a_p Z (Z^T Z)^p),
   independent of the choice of SVD. OK.
 - Var(c) = (1-beta)/beta = omega^2, so omega^2 is the right constant. Z_0 is the iteration
   started from f_{-1} = 0. OK.
 - Weak convergence of nu_n on [-L, L] gives convergence of all moments. OK.
 - In the reference model all limits used in the hypotheses exist: f_i[Z] is a polynomial in
   X, G, and (X, G) have converging compatible traces (X bi-orthogonally invariant, bounded;
   G Gaussian). So v_{i+1} is well defined. OK.

P2. Meaning of the first hypothesis. By Gaussian integration by parts,
   <f[Z], G>_n -> v * sum_p a_p sum_{a+b=p} tau((ZZ^T)^a) tau((Z^T Z)^b), and <X, G>_n -> 0.
   So for v > 0 the hypothesis is "normalized divergence of f at Z vanishes".
   Check for z^3: direct expansion of tau(G^T (X+G)(X+G)^T (X+G)) gives 2 v m_2 + 2 v^2 = 2v(m_2+v);
   the divergence formula gives v * 2 * (m_2 + v). Agree.
   Consequences: linear f(z) = a z is admissible only for a = 0 (if v > 0); the cubic family
   f(z) = b (z^3 - 2 (m_2 + v) z) is admissible. So the hypothesis set is not empty and contains
   nontrivial iterations.

P3. Hypotheses satisfiable only trivially? No. Also checked which v_i can vanish:
   if v > 0, m_2(nu) > 0 and |f[Z] - X|_2 -> 0, then with g(z) = z - f(z), g[Z] ~ G and
   tau(X G^T X G^T) -> integral f^2 g^2 d mu_Z; freeness of X and G gives 0 on the left, mu_Z has
   infinite support for v > 0, so the polynomial f g vanishes identically, i.e. f = 0 or g = 0,
   contradicting m_2 > 0 or v > 0. Hence v_i > 0 for all i iff nu != delta_0.
   So the vacuous-hypothesis branch (v_i = 0, G = 0, every f_i admissible) occurs exactly when
   nu = delta_0, and then every v_i = 0.

P4. Degenerate case nu = delta_0 (e.g. S of rank o(n), or S = n^{-1/4} I). Claim A then asserts
   that every normalized compatible trace of X, Z_i tends to 0 for arbitrary odd f_i.
   - Rank-one S = diag(L,0,...,0), i = 0: X = L u v^T, N_0 = -L D_u C D_v, operator norm
     <= L max|u_j| max|v_k| ||C|| = O(log n / sqrt n) -> 0; all traces -> 0. OK.
   - Linear f_0(z) = a z: Z_1 = gamma_1 B o X (entrywise recursion), traces -> 0. OK.
   - General: replacing S by tS makes each trace a polynomial in t with no term of degree < 2,
     so if Claim B's limit polynomial is uniform in S (see P8) it has no constant term and
     vanishes at nu = delta_0. Consistent; not independently proved (heuristic).
   - Looked for an operator-norm blow-up (Schur multiplication by C can inflate norms by
     sqrt n when the argument is correlated with C, e.g. C o C has mean omega^2 J). Such a
     J-type spike needs nonzero entry means. The law of (X, Gamma) is invariant under
     X -> D_1 X D_2 with diagonal sign matrices, and Z_i -> D_1 Z_i D_2 equivariantly, so
     E Z_{i,jk} = 0 and E Z_{i,jk} Z_{i,jk'} = 0 for k != k'. No spike of this kind. OK.

P5. Step i = 0 of Claim A (exact at leading order). N_0 = -C o X has, given X, independent
   centred entries with variance omega^2 X_{jk}^2; entries of X are O(L sqrt(log n / n))
   uniformly (X_{jk} = <u_j, S v_k>, u_j uniform on the sphere, |S v_k| <= L), row sums
   sum_k X_{jk}^2 = (X X^T)_{jj} concentrate at m_2. Checked against the reference model:
   - tau(X^T N_0) -> 0. OK.
   - tau(X^T N_0 X^T N_0) = omega^2 n^{-1} sum X_{jk}^4 = O(1/n) -> 0. OK (reference 0).
   - tau(X^T X N_0^T N_0) -> omega^2 m_2^2 = v_0 m_2. OK.
   - tau((N_0^T N_0)^2) -> 2 omega^4 m_2^2 = 2 v_0^2. OK.
   - tau(X X^T N_0 X^T X N_0^T) -> omega^2 m_2^3 = v_0 m_2^2. OK.
   - Full fourth moment: tau((Z_0^T Z_0)^2) -> m_4 - 2 m_2^2 + 2 m_2^2 / beta^2
     = m_4 + 4 v_0 m_2 + 2 v_0^2, equal to the reference value for X + G. OK.
   The non-flat, X-dependent variance profile and the non-Gaussian law of c did not show up
   in any of these at leading order.

P6. Step i = 1 with the admissible cubic f_0 = b (z^3 - 2 (m_2+v_0) z) (heuristic past the
   leading term).
   - Self-interaction: (Z_0 Z_0^T Z_0)_{jk} = W_{jk} + Z_{0,jk} (rho_j + gamma_k) + Z_{0,jk}^3 with
     W_{jk} free of c_{jk} and rho_j + gamma_k -> 2 (m_2 + v_0) (uses E (1-c)^2 = 1/beta).
     The linear term of f_0 cancels this exactly, so E_{0,jk} = b W_{jk} - X_{jk} + O(n^{-1}),
     not depending on c_{jk} at order n^{-1/2}.
   - <X, Z_1>_n - m_2 = <X, C o E_0>_n -> b [ -2 v_0 (m_2+v_0) + 2 (m_2+v_0) v_0 ] = 0. OK.
   - |Z_1 - X|_2^2 = n^{-1} sum c^2 E_0^2 -> omega^2 lim |E_0|_2^2 = v_1, given P5. OK.
   - Mask reuse: looked for O(1) contributions from pairing a c in N_1 with a b hidden inside
     E_0 at another position. Examples computed: the 2x2-block term of tau(X^T N_1 N_1^T N_1)
     is O(n^{-2}); the block term of tau((N_1^T N_1)^2) is O(n^{-1}); off-diagonal terms of
     tau(X^T N_1 N_1^T X) and of tau(N_1 X^T X N_1^T) are O(n^{-1}). All vanish.
   - Memory through earlier iterates (diagonal of T_i C T_{i-1}, T = Jacobian of f): the
     (jk),(jk) term is killed by the divergence condition on both steps; the remaining terms
     are generic entries of products, O(n^{-1/2}) relative. No surviving term found.
   - Third cumulant of c (nonzero unless beta = 1/2): every extra occurrence of c_{jk} carries
     an extra factor X_{jk} or E_{.,jk} = O(n^{-1/2}); suppressed.

P7. Why A is not obviously standard, and what was checked about it. In vectorized form this is
   OAMP with coordinate subsampling as the sensing operator; the invariance available is
   O(n) x O(n) acting as U (x) V, not Haar on O(n^2), and the denoiser is non-separable. The
   usual OAMP theorem therefore does not apply directly. The probes in P6 are the places
   where the smaller symmetry group could have produced an extra term; none appeared.

P8. Claim B (heuristic support). Each trace is a sum over index tuples of products of b's and
   X-entries. Taking E over b merges vertices of a closed walk, so every resulting X-graph is
   connected with all degrees even, hence 2-edge-connected; the Mingo-Speicher bound then gives
   O(n) with constant depending only on L, so normalized traces are bounded uniformly in S.
   Only even power sums of S can appear (each column index of U and of V must occur an even
   number of times). The dependence on beta is rational (powers of 1/beta), which is compatible
   with the statement since beta is fixed. Linear non-admissible f gives Z_i = gamma_i B o X,
   for which B holds by P5. No divergent or non-deterministic limit found.

COVERAGE:
Tried: conventions; non-emptiness of hypotheses; meaning of the divergence hypothesis; the
branch v_i = 0; nu = delta_0 including rank one and vanishing-norm S; S = I and general S at
i = 0 through fourth-order moments; i = 1 for the cubic through second-order quantities and
selected third/fourth-order mask-reuse terms; sign-symmetry argument against rank-one spikes;
boundedness of all traces for B.
Unchecked:
 - Any complete argument for i >= 1. The power counting in P6 is by example, not exhaustive.
 - i >= 2 beyond the Jacobian-product sketch; denoisers of degree >= 5 (only the divergence
   formula was checked there, not the cancellation in the actual model).
 - That first-order divergence-freeness in the Gaussian reference model is the only condition
   needed for the Bernoulli mask at every order (it was sufficient in every term examined).
 - Concentration of diagonal entries such as ((Z_i Z_i^T)^a)_{jj} for i >= 1, which the
   cancellation in P6 needs and which is not a compatible trace.
 - Variance bounds (convergence in probability, not only in expectation).
 - Uniformity in S of the limit polynomial in Claim B, used in P4.

DEPENDENCIES:
 - Gaussian integration by parts: standard, used and cross-checked on z^3.
 - Asymptotic freeness of bi-orthogonally invariant X and Ginibre G (compatible traces):
   recalled, not re-derived; moments used were computed directly.
 - Mingo-Speicher bound for graph sums (2-edge-connected graphs give exponent 1): recalled
   from memory, not checked at the source.
 - Fourth moments of Haar orthogonal entries (3/(n(n+2)), 1/(n(n+2))): recalled, standard.
 - No source was consulted in this stage.

EXPOSURE:
 - Files read: START.md, statement.md. proof/ not opened. No other folder, no memory files.
 - Tools: file read/write only. No code run, no web lookup, no subagents.
 - Earlier knowledge: none of this specific claim or its proof. General background recalled:
   OAMP/VAMP state evolution for divergence-free denoisers; turbo-type algorithms for matrix
   completion (TARM, Xue-Ma-Yuan), where I recall state evolution being reported as only
   approximate for low-rank completion with rank-truncation denoisers, a regime (nu = delta_0,
   non-polynomial f) outside this statement; universality results for AMP with semi-random
   matrices (Dudeja-Lu-Sen); traffic-distribution results for invariant matrices (Male et al.).
   These recollections were not verified.

RESOURCES:
 - Model: Claude Fable 5.2 (claude-fable-5-2). Effort setting: not visible to me.
 - Time: not measured; one uninterrupted pass of paper reasoning (rough estimate 15-25 minutes).
