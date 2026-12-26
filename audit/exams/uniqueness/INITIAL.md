STAGE: INITIAL

VERDICT (one for each claim):
- Claim A(a): NOT-BROKEN (I also found a short proof; see probe A1)
- Claim A(b): NOT-BROKEN (no counterexample; not proved by me)
- Claim B: NOT-BROKEN (no counterexample; not proved by me)
- Claim C: NOT-BROKEN (follows from Claim B if B holds; see probe C1)

EVIDENCE: exact probes and their results. All were done on paper; no code was run.

Conventions checked first.
- P0. D is the dimension of O_S. The stabilizer of S under (U,V) -> U S V^T is
  {(U,V): U,V block diagonal along the distinct values of s, U_j = V_j on each positive block,
  U_0, V_0 free on the zero block}, of dimension sum_j m_j(m_j-1)/2 + z(z-1). Hence
  dim O_S = n(n-1) - z(z-1) - (1/2) sum_j m_j(m_j-1) = D. Spot checks: S=I gives n(n-1)/2;
  S=0 gives 0; distinct positive values give n^2-n; rank one gives 2(n-1); n=2 cases (1,0),(1,1),(1,2)
  give 2,1,2. All agree with direct counts.
- P0'. The hypothesis D + delta n^2 <= m <= n^2 of A(b) is satisfiable (S=I, delta < 1/2; S=0, delta <= 1)
  and forces n + z(z-1) + (1/2) sum m_j(m_j-1) >= delta n^2, so some block (zero block or one
  multiplicity block) has size of order n. For distinct singular values A(b) is vacuous. This is a
  scope remark, not a defect.

Claim A(a).
- A1 (proof sketch, hence no counterexample can exist unless the sketch is wrong). The law of X is the
  invariant probability measure on the compact real-analytic manifold O_S, which is absolutely
  continuous with respect to its volume. Fix Omega and the seed. pi = (restriction to Omega) is
  real-analytic on O_S and m < D. On each connected component let r <= m be the maximal rank of d pi;
  the set where the rank is < r is a proper analytic subset, hence null. Off it, the constant rank
  theorem makes pi locally a coordinate projection R^D -> R^r with fibres of dimension D - r >= 1.
  The set G = {x : f(S, Omega, pi(x), seed) = x} is measurable and meets each fibre of pi in at most
  one point, so it is null by Fubini in each chart. Integrate over Omega and the seed.
  Degenerate cases: D = 0 makes m < D impossible (vacuous). O_S has two components when z = 0 and
  one when z >= 1; the argument is per component.

Claim A(b). Attempts to break it:
- A2. S = 0: O_S = {0}; trivially true.
- A3. Rank one (S = diag(1,0,...,0)): X = u v^T, D = 2(n-1), revealed density >= delta. Uniqueness
  among unit-norm rank-one matrices follows from connectivity of the bipartite graph of Omega plus
  nonvanishing entries; connectivity holds with probability -> 1 at constant density. Not broken.
- A4. Discrete symmetries. Y = D_1 X D_2 (sign matrices), Y = X^T, Y = P X Q (permutations) lie in O_S.
  Entries of X are a.s. nonzero and generic unless S = 0, so agreement on Omega forces d_i d'_j = 1
  along a connected bipartite graph, i.e. Y = X. Not broken.
- A5. Reflections for S = I. Y = (I - 2uu^T) X agrees with X on Omega iff supp(u) x supp(X^T u) is
  contained in the unrevealed set; for generic X this needs an unrevealed a x b rectangle with
  a + b > n. Explicit exact instance: n = 3, the 2 x 2 block unrevealed, 5 >= D = 3 entries revealed:
  by the CS decomposition there are exactly two orthogonal completions, X and X - 2 u v^T with
  u perpendicular to the revealed part of the two rows, v likewise for columns (I checked that
  X^T(u,0) = (v,0), so this is a reflection times X). So m >= D with a fixed pattern does NOT
  suffice; randomness of Omega is essential. For random Omega with unrevealed density q < 1, the
  union bound sum over a+b=n+1 of C(n,a)C(n,b) q^{ab} <= 2 sum_j (n^2 q^{(n+1)/2})^j -> 0. Not broken.
- A6. Rank-deficient S, rectangle obstructions. For rank r, z = n - r, rank-r completions that differ
  on an unrevealed rectangle need a >= z+1 rows (or columns) and then b >= r+1 columns to absorb the
  r singular value constraints (distinct positive values); area >= about 2n, probability of such an
  unrevealed rectangle -> 0 for q <= 1 - delta. One fully unrevealed column in rank one gives a sign
  ambiguity, probability n q^n -> 0. Not broken.
- A7. Small-support perturbations when the unrevealed density q is a small constant (then unrevealed
  k x k blocks with k of order log n do exist). (i) Large zero block: with a, b <= z the block is
  forced by Z = P M^+ Q, so no perturbation. (ii) Large multiplicity block (value a, multiplicity
  mu n): Y^T Y - a^2 I must keep rank (1-mu)n while agreeing with X^T X - a^2 I off a small cross;
  for X in general position this forces E = 0 when a, b are small. Not broken (general position was
  assumed, not proved).
- A8. Near-coincident values: S_eps = diag((1+eps) I_{n/2}, I_{n/2}), eps -> 0. D jumps from n^2/2 at
  eps = 0 to 3n^2/4 for eps > 0. Blow-up at eps -> 0 gives the limiting problem "recover (A, P') in
  Skew x Gr(n/2,n) from m entries of W(A + P')", dimension 3n^2/4, again over-determined by
  delta n^2. No dimension defect found. Uniformity of the probability bound in S (a continuum of
  values and exp(O(sqrt n)) multiplicity patterns) is something the proof must supply; I could not
  test it at this stage.
- A9. Counting: unknowns minus equations = -delta n^2 for S = I; consistent, no sub-count violation
  found for column-supported tangent vectors X A_{JJ}.

Claim B.
- B1. Reformulation: with P = Q Q^T, rows q_i in R^r, the ratio at step t+1 is the Schur complement
  s_j(T) = dist^2(q_j, span q_T) = diagonal entry j of the projection onto range(P) intersect {x_T = 0}.
  Exact identity: given P_TT nonsingular, the average of s_j(T) over j not in T is (r-t)/(N-t) >= c.
  So the claim is a concentration statement; the threshold c/2 sits below the exact mean.
- B2. "In particular positive definite": correct, leading minors positive for a symmetric matrix.
- B3. Small N: P_jj >= r/N - C N^{-1/5} >= c - C N^{-1/5}; for N < (2C/c)^5 the bound is absorbed in
  the constant. No degenerate failure.
- B4. P = I - vv^T, v flat: ratios (N-t-1)/(N-t); fine.
- B5. Block-diagonal P with blocks of size b: flatness forces b >= const N^{2/5}; failure needs a
  constant-size deviation of a hypergeometric count in a block: exp(-const N^{2/5}). Not broken.
- B6. Most dangerous case found: P = I - 1_B 1_B^T / b with |B| = b = N^{1/5}/C (this meets the
  hypothesis with equality in the off-diagonal bound). The minor along T is 1 - |T cap B|/b; a ratio
  falls below c/2 iff B is contained in T; probability about (1-c)^b = exp(-const N^{1/5}), below any
  power of N with a constant depending on C, c. Not broken, but shows the flatness exponent matters:
  with flatness 1/log N the claim would fail.
- B7. Exact low-rank clusters among the q_i are excluded by the trace/eigenvalue <= 1 argument.
- B8. Heuristic drift analysis of the elimination process P -> P - P e_j e_j^T P / P_jj: the diagonal
  follows mu_t = (r-t)/(N-t) with bounded amplification (N - t >= cN) and quadratic variation of
  order (flatness)^2. Consistent with the claim; this is a heuristic, not a proof.
- B9. Note lambda_min(P_TT) can be of order c^2 (free-probability edge for Haar P, rho = 1/2 + c/2,
  tau = 1/2 - c/2), so the claim cannot be proved through lambda_min; it is a statement about the
  ratios only. No contradiction with the claim.

Claim C.
- C1. Tangent space at X: T = {XA : A skew}; orthogonal projection onto T is M -> (M - X M^T X)/2,
  with matrix entries (1/2)[delta_ik delta_jl - X_il X_kj]. For X = H/sqrt n, I - P_T has diagonal
  (1/2)(1 + 1/n) = rank/N exactly (N = n^2, rank n(n+1)/2) and off-diagonal entries of modulus
  1/(2n) = N^{-1/2}/2. T meets the coordinate subspace of the unrevealed set trivially iff the
  compression of I - P_T to the unrevealed set is positive definite. With k = n^2 - m <= (1/2-delta)n^2,
  rank - k >= delta n^2. So Claim B with c = delta gives Claim C with failure probability
  O(n^{-22/5}); injective differential gives local uniqueness. C stands or falls with B.
- C2. Structured attack on Sylvester H: any nonzero B = HA (A skew) supported on s entries needs
  s >= sqrt n (Gram matrix n I - H_{I,J} H_{I,J}^T is positive definite for s^2 < n); Kronecker
  product kernels A_1 (x) J have support two full rows. No small unrevealed pattern obstructs.
- C3. n = 2 checked by hand: true.

COVERAGE:
- Tried: dimension/convention checks; degenerate S (zero, rank one, identity, two-block, near-coincident
  values); discrete symmetries; rectangle and small-support obstructions; union bounds for the
  obstructions found; exact n = 2 and n = 3 instances; structured projections for B (rank-one defect,
  block diagonal, Fourier/Hadamard type considered); reduction of C to B.
- Unchecked: global uniqueness in A(b) beyond the listed obstruction classes (non-rectangular
  patterns, the regime rank = rho n with density just above the dimension count); uniformity in S of
  the probability in A(b); a rigorous concentration proof for B; whether the rate N^{-11/5} is
  attainable by the intended method. None of these is evidence against the claims.

DEPENDENCIES:
- Used from memory, standard, not looked up: constant rank theorem; measure-zero of proper analytic
  subsets; Fubini; CS decomposition of an orthogonal matrix; connectivity threshold of dense random
  bipartite graphs; free-probability edge formula for a product of two free projections (used only
  for remark B9).
- Unresolved: none of the statement's own dependencies are visible at this stage.

EXPOSURE:
- Files read: START.md, statement.md. I listed the top-level folder (saw the names proof/ and
  SHA256SUMS) and did not open either.
- No web search, no code, no subagents, no memory files.
- Earlier knowledge: none of this specific claim or its authors' notes. General background in matrix
  completion and random matrix theory only.

RESOURCES: Claude Fable 5.2 (claude-fable-5-2); effort setting not visible to me; roughly one long
reasoning pass, on the order of 15-25 minutes of model time (not measured).
