STAGE: PROOF-AUDIT

VERDICT (one for each claim):
- Claim A (Lemma 16): VERIFIED
- Claim B (Lemma 38): VERIFIED

Both verdicts are conditional on the classical facts listed under DEPENDENCIES as "not
confirmed at a source". No step of the argument was found unsupported. Several steps are
written tersely and I had to complete them; the completions are routine and are recorded in
EVIDENCE and ERRATA so that a reader can judge whether "routine" is fair. One sentence of the
motivating text in Section 5.1 is false at beta = 1/2 (ERRATA 1); it is not used in the proof.

CLAIM:
- A. Exactly Claim A of statement.md = Lemma 16 of the excerpt: X = U S V^T, U, V independent
  Haar on O(n), 0 <= s_i <= L, nu_n => nu, Gamma i.i.d. Bernoulli(beta) independent of X, fixed
  odd polynomials f_i satisfying (24) in the reference model. Conclusion: for each fixed i, every
  normalized trace of a compatible product of X, Z_i converges in probability to the reference
  value at variance v_i; in particular |Z_i - X|_2^2 -> v_i. No rate, no operator-norm statement,
  no joint statement across different iterates.
- B. Exactly Claim B = Lemma 38: for arbitrary fixed odd polynomials and fixed beta, every
  normalized trace of a compatible product of X and iterates converges in probability to a
  deterministic limit, which is a polynomial (the same for every nu; coefficients depend on beta
  and on the program) in finitely many even moments of nu and in the coefficients of the f_i.

EVIDENCE (by item of COVERAGE.md):

1. Error recursion and the example f_0(z) = z.
   Z_{i+1} - X = (f_i[Z_i] - X) - P_Gamma(f_i[Z_i] - X)/beta = (I - P_Gamma/beta)(f_i[Z_i] - X). OK.
   Multiplier: 1 off Gamma, 1 - 1/beta = -(1-beta)/beta on Gamma; mean (1-beta) - (1-beta) = 0;
   variance (1-beta) + (1-beta)^2/beta = (1-beta)/beta. OK.
   Appendix normalization: xi = (I - P_Gamma - p_0)/sqrt(p_0 beta) takes sqrt(beta/p_0) w.p. p_0
   and -sqrt(p_0/beta) w.p. beta; mean 0, variance beta + p_0 = 1; omega xi = I - P_Gamma/beta. OK.
   xi^2 = 1 + kappa xi with kappa = (1-2p_0)/sqrt(p_0(1-p_0)): checked on both values. OK.
   Example: Z_0 - X = -(I - P/beta) X, so with f_0 = z, Z_1 - X = -(I - P/beta)^2 X; squared norm
   -> m_2 E c^4 = m_2((1-beta) + (1-beta)^4/beta^3). OK. Fresh-noise prediction is omega^4 m_2.
   The difference is m_2 (1-beta)(1-2beta)^2/beta^3 = omega^4 kappa^2 m_2, which is ZERO at
   beta = 1/2. So "and not to omega^4 m_2" is false there (ERRATA 1). The same value comes out of
   the appendix calculus: xi(xi X) = X + kappa xi X, norm^2 omega^4 (1 + kappa^2) m_2. Consistent.

2. Lemma 38 (Claim B).
   - Expansion: every iterate is a polynomial in X, X^T with entrywise masks; a trace of a
     compatible product is a sum over closed walks of edges O_L S O_R^T and transposes, a mask on
     a sub-product being a bit at the cell (L-endpoint, R-endpoint) of that sub-walk. OK.
   - Mask weight: for an exact partition of the vertices the weight is beta^(number of distinct
     cells) times fixed powers of 1/beta; it is a function of the partition, bounded, and uses
     b^m = b, so repeated use of one bit is handled exactly and nothing is replaced by a
     Gaussian. OK. ("Incompatible requirements" arise only if the multiplier is split into
     erased/revealed indicators; harmless.)
   - Index rules [22, Lemma 2.2], checked at the source (see DEPENDENCIES): exponent of n for an
     outer pairing sigma and inner pairing eta is v - s - dist(sigma,eta) - dist(eta,beta') <= 0.
     Two independent Haar matrices: the expectation factorizes over the two types, the
     Weingarten exponents and distances add, and the genus argument is carried out on all 2d
     half-edges without reference to type, so interlacing of an L-class with an R-class is also
     excluded. Deterministic matrices that occur: S and identity here; block-constant diagonal
     basis edges in C.2. All bounded with converging normalized traces of products. OK.
   - Evaluation: equalities-only sum for a noncrossing partition = product of normalized traces
     of the cut cycles (diagonal of a Haar conjugate -> its normalized trace, uniformly); exact
     partitions by descending subtraction, crossing coarsenings being o(1). I checked the key
     combinatorial point: a coarsening that identifies non-base vertices of two cut segments
     interlaces with the base class, so noncrossing coarsenings are pairs of noncrossing
     coarsenings of the segments, and the product form passes to exact partitions. OK.
   - Even moments only: each cut cycle is a closed walk alternating L, R, of even length 2k,
     giving tau(S^{2k}) = m_{2k}(nu_n) -> m_{2k}(nu). Polynomial dependence on coefficients of
     f_i: multilinearity. The polynomial does not depend on nu. OK.
   - Concentration: for two copies, joined partitions are o(1) (rule 1); for unjoined ones the
     Haar sums factor (rule 2) and the cells of the two cycles are disjoint, so mask weights
     factor. Variance -> 0. OK.

3. Finite model (C.2).
   - Algebra: same-type edges = all block-constant diagonal matrices (dimension = number of
     blocks); cross edges = span of indicators of positive blocks. Closure checked for all four
     type patterns (same.same, same.cross, cross.same, cross.cross^T); the zero-block indicator
     is never produced as a cross edge. X = sum_a s_a sqrt(pi_a) e_a exactly. OK.
   - Basis and n: Gram-Schmidt at each n w.r.t. tau_n on a fixed list starting with I; limits of
     the Gram matrix are nondegenerate because limiting proportions are positive, so norms stay
     bounded and structure constants converge. Words are index sequences; their realizations
     depend on n. OK.
   - Reduced words, letters, marks: marks are nested or have disjoint interiors; two marks never
     span the same interval since [.] is not applied to a single letter; with all same-type
     vertices distinct, distinct intervals give distinct cells. Adjoint of an L->R letter is
     R->L, so no letter is self-adjoint. OK.
   - Dropping the diagonal of a centered same-type edge: |(O D O^T)_{xx} - tau(D)| -> 0 uniformly
     in x by [26, Thm 5.17] plus a union bound (Lipschitz constant 2||D||). See ERRATA 2 for O(n).

4. Lemma 39.
   - First claim. <T_u,T_w> is one cycle (w forward, u backward). A cell met once kills the term;
     marks within one path are on distinct cells; so every mark is matched to exactly one mark
     of the other path, weight E xi^2 = 1 (no cell is met three times, so kappa does not enter).
     Order: I checked that an inversion of two identified pairs interlaces on the cycle.
     Hence the anchor sequences of the two paths are identified position by position; in a
     reduced word every interior vertex is an anchor (two consecutive expanded edges are
     separated by a letter boundary), so all vertices are identified and the cycle cuts into
     digons. Each digon gives n^{-1} sum_{a != b} e[a,b] e'[a,b] = <e,e'> - (diagonal part);
     the diagonal part is o(1) for centered same-type edges and absent for cross edges. Result:
     product of Kronecker deltas, equal to 1 iff edges and mark intervals agree, i.e. u = w.
     Empty word: tr(T_w) = 0 exactly for nonempty w since endpoints are distinct. Variance: joined
     partitions negligible, cells of unjoined copies disjoint. OK.
     Hand checks: |T_{[e]}|_2^2 -> 1; |T_{[e_a] D [e_b]^T}|_2^2 -> 1 by direct summation.
   - Two adjacent edges. The middle vertex m is not an anchor; in a leading partition it can
     only meet the middle vertex of the other copy. So the gap contributes the inner product of
     the "simple" two-edge paths P_2. Checked all type patterns:
       same,same:  P_2 = offdiag(DE) - diag(D)E - D diag(E) (off-diagonal part);
       cross,cross^T: P_2 = offdiag(DE) exactly;
       same,cross and cross,same: P_2 = DE - diag(D)E resp. DE - D diag(E).
     Error terms have operator norm -> 0; offdiag(DE) = offdiag((DE)^o) and diag(DE) -> tau(DE).
     So |P_2 - T_{(DE)^o}|_2 -> 0, and the three-term expansion of the squared difference of the
     two word sums factors through the other digons (each -> 1). OK.

5. Lemma 40.
   - No further shared vertex: concatenation, by definition of T; if two edges meet at the seam,
     Lemma 39. OK.
   - Returns. With x the shared vertex farthest from the seam on F: (i) an interior vertex of the
     return identified with an exterior vertex interlaces with the class of x; it cannot lie in
     the class of x because its own factor already contains that label. Checked also when both
     halves share the base label (classes {a, x*, x*'} and a pair across the two returns
     interlace). (ii) A mark from strictly inside to strictly outside: no partner on the other
     half (interior label absent there); a partner on the same half lies on the other factor and
     its endpoint matching the outer endpoint o is a shared vertex; label(o) != x because o's
     factor already contains x; hence that shared vertex is exterior and farther out than x
     (I checked both cases, mark on F and mark on w, using the nesting of shared pairs).
     Contradiction. (iii) Every mark inside the closed return has an interior endpoint, so it is
     matched inside the return on the other factor.
   - F a letter: outer mark runs from start a to the seam (interior), so a = x; partner on w has
     labels (a, seam) hence spans [first vertex of w, x*]; any enclosing mark of w starts at the
     same vertex and either ends beyond x* (excluded by (ii)) or spans the same interval
     (impossible). So the return is F against the first top-level letter of w, fully retraced;
     gamma = product of edge pairings = 1 iff that letter is y^T.
   - F an edge: no mark may lie in the return, so w cannot start with a letter, and after its
     first edge E the next vertex must be x* (otherwise a letter would start at an interior
     vertex). Requires end types of DE to agree; J[a,b] = (diag(DE)_a + o(1)) T_{w'}[a,b] and
     diag(DE) -> tau(DE) uniformly. OK.
   - E<J,T_{w'}> -> gamma and E|J|^2 -> gamma^2: return cells each contain an interior label and
     so are private to their return, multiplicity exactly 2, weight 1; the two copies of w' pair
     as in Lemma 39. Hence E|J - gamma T_{w'}|^2 -> 0. Other groups have no leading partition.
   - Mask formulas: exact, path by path, from the definition of T_{[w]} and xi^2 = 1 + kappa xi.
   - Small errors stay small: every fixed expression has E of each even normalized Schatten
     moment = O(1) (rule 1 on each of finitely many exact partitions; weights are bounded since
     xi is bounded). Errors are themselves fixed expressions, so interpolation gives smallness in
     each Schatten norm, Hoelder gives products, and |xi o Delta|_2 <= max|xi| |Delta|_2. OK.
   - Hand checks of the calculus against direct summation (S = I, y = [e]):
     tau((T_y T_y^T)^2) -> 2; <xi(g g^T g), g> -> 2 kappa and <xi(g g^T g), X> -> 2 with g = T_y,
     both obtained directly (terms r = a and s = b, E xi^3 = kappa) and from the rules. Agree.
     Bare part of Z_0 Z_0^T Z_0 from the rules: 2 (m_2 + v_0) g, equal to the Stein value found
     independently in Stage 1 (P2, P6).

6. Lemma 41.
   - Trace = coefficient of the empty word: tau(T_w) -> 1_{w empty} (Lemma 39), errors by 5.
   - String recursion. I wrote the left actions as operators on reduced words: an edge
     multiplies the leading deterministic coefficient (tau-part + centered part), a letter y
     creates y or annihilates a leading y^T. After a cyclic rotation so that a letter y is
     first, c_0(y M_1...M_k) = sum over j with M_j = y^T of c_0(M_1..M_{j-1}) c_0(M_{j+1}..M_k):
     the prefix in front of the created y^T evolves exactly as it would from the empty word,
     the only extra possibility being annihilation of that y^T by another y, which is a
     different term of the sum. OK.
   - Gaussian recursion: E G_{xy} F = n^{-1} E dF/dG_{xy}; partner G^T gives tau(W_1) tau(W_2);
     partner G gives n^{-2} tr(.) = O(1/n); other matrices are independent. Factorization by
     Poincare: gradient norm^2 of a normalized trace is O(1/n), variance O(n^{-2}). Same
     recursion, same base case (products of edges: tau of the diagonal product). OK.
   - Consequence used later: distinct letters, including a letter and the letters nested inside
     it, are asymptotically independent Ginibre matrices, free from the deterministic edges.

7. Lemma 16 in the finite model.
   - i = 0: Z_0 - X = -omega xi X = -omega sum_a s_a sqrt(pi_a) T_{[e_a]}, norm^2 omega^2 m_2 = v_0.
   - Step: N_i ~ sum_y c_y T_y with sum c_y^2 = v_i; by Lemma 41 traces of (X, X + N_i) are those
     of (S, S + G), G = sum c_y G_y, i.e. the reference model at v_i (G is bi-invariant). The
     coefficient of a bare letter y' in the reduced expansion of f_i[Z_i] - X is
     lim <f_i[Z_i] - X, T_{y'}> = lim tau(G_{y'}^T (f_i[S+G] - S)); write
     G_{y'} = (c_{y'}/v_i) G + H with H independent of G: the H part vanishes, the G part vanishes
     by (24). Letters outside the list have c_{y'} = 0 and are covered by the same line. Only
     letters of the current alphabet can occur as bare words. So the expansion is a finite
     combination of non-bare cross words w, xi maps each to the letter [w], distinct w give
     distinct orthonormal letters, and the norm^2 is omega^2 lim |f_i[Z_i] - X|_2^2 = v_{i+1}
     (a trace polynomial, so equal to the reference value). o(1) bare components at finite n go
     to xi T_{[w]} = T_w + kappa T_{[w]} with vanishing coefficients. OK.
   - v_i = 0: N_i ~ 0, f_i[Z_i] - X ~ f_i[X] - X lies in the cross-edge space, no bare word. OK.
     (This branch is in fact empty when X != 0: v_i > 0 for all i iff m_2 > 0; Stage 1, P3.)

8. General nu by moment matching.
   The target limit is P(m(nu)) with P universal (item 2). v_j, the two conditions in (24) for
   j < i, and the reference trace are polynomials in v's and finitely many even moments (traces
   of polynomials in S and a Ginibre matrix). Caratheodory on the compact curve
   t -> (t^2,...,t^{2K}), t in [0,L], gives a finitely supported nu' with the same moments up to
   2K. Then v_j' = v_j by induction on j, (24) holds for nu', the finite model gives
   P(m(nu')) = R(m(nu'), v_i), and both sides are unchanged on returning to nu. Convergence in
   probability for X itself is Lemma 38. If nu = delta_0 then nu' = delta_0, X' = 0, limit 0.
   Everything on both sides depends only on matched moments. OK.

9. Dependence on [22, Lemmas 2.6-2.8].
   The excerpt does not use 2.6-2.8 as black boxes. Lemmas 39-41 are proved in the excerpt,
   following the same plan sentence by sentence, and rest only on [22, Lemma 2.2] and Haar
   concentration. The extension to several basis edges per type pair is argued, not assumed.
   The places where it matters, each checked above: [22] identifies a non-identity edge by its
   end types, the excerpt instead uses a tau-orthonormal basis and gets Kronecker deltas from
   digons; the product of two edges is expanded linearly as tau(DE) + (DE)^o instead of a single
   edge; gamma = lim tau(DE); the basis depends on n. [22, Lemma 2.4] (no triple marks) is not
   needed: in every expectation the excerpt takes (two paths in 39; the returns and tails in 40)
   I verified that no cell is met more than twice at leading order.

COVERAGE:
- Line by line: Section 5.1 up to Lemma 16; Appendix C.1, C.2, Lemmas 39, 40, 41, C.3
  (excerpt.pdf and traces.tex/iteration.tex compared; no discrepancy noticed between PDF and TeX).
  [22] Section 2.2 (Lemma 2.2 with its proof), 2.3, 2.4 (Lemmas 2.6, 2.7 and the paragraph after
  2.7), 2.5 (Lemma 2.8).
- Only read: [22] abstract, Section 1, 2.1, Remark 2.3, Lemma 2.4, Sections 2.6-2.7 (none used by
  the excerpt); the elementary proof inside [22, Lemma 2.2] that invariant tensors of O(n) are
  spanned by pairings (I relied on the classical theorem instead); references.tex.
- Not reached: [22] from Section 3 on (not used). The rest of the draft is not in the excerpt
  (Theorem 1(a), "fixed program" definition, standing assumptions).

DEPENDENCIES:
Confirmed at the source:
- [22, Lemma 2.2] rule 1: exponent count, v <= loops(alpha,sigma), triangle inequality for
  dist = d - loops (half the transposition length of the product of the two involutions),
  Euler characteristic chi = 2s, spheres, noncrossing, no joined cycles: followed in full.
  Weingarten bound O(n^{-r-dist}) by Neumann expansion of the normalized Gram matrix: followed.
  Rule 2: loop removal and the passage to exact partitions: followed (see item 2). Rule 3: immediate.
- [26, Theorem 5.17]: read in the author's copy. It states concentration
  P(F >= EF + t) <= exp(-(n-2) t^2 / (24 L^2)) for L-Lipschitz F on products of SO(n), SO^-(n),
  SU(n), U(n), Sp(2n). It does not list O(n); see ERRATA 2.
Not confirmed at a source (classical, used as known):
- Invariant tensors of O(n) are spanned by pair indicators (first fundamental theorem); [22]
  cites its reference [2] for this, which I did not open.
- Gaussian integration by parts and Poincare inequality; bounded moments of the operator norm
  of a Ginibre matrix; Caratheodory's theorem; Hoelder and interpolation for Schatten norms.

ERRATA:
Wrong or imprecise text
1. Section 5.1, example with f_0(z) = z: "and not to omega^4 m_2(nu)" is false at beta = 1/2
   (and when m_2 = 0). The two values differ by m_2 (1-beta)(1-2beta)^2/beta^3. Correction: "which
   differs from omega^4 m_2(nu) unless beta = 1/2"; at beta = 1/2 the error is exactly -X
   (Z_1 = 0), so the Gaussian prediction still fails, but not in the squared norm. Not used
   in any proof.
2. C.2 and Lemma 39, "by concentration of Haar measure" for O_L, O_R Haar on O(n): [26, Thm 5.17]
   covers the cosets SO(n) and SO^-(n), not O(n). Correction: condition on the coset; the
   functions used, (O D O^T)_{xx} = sum_a O_{xa}^2 D_a, have the same mean tau(D) on both cosets
   (flip the sign of one column), so the bound holds on O(n) with the same constant.
3. Lemma 38, statement: say that the polynomial is the same for every nu (it depends on the
   program and on beta, rationally in beta). The moment-matching step in C.3 uses this. The
   proof gives it. "Fixed program" is not defined in the excerpt.
4. Lemma 40, proof, the sentences "A partner on this half ... farther out than x. Its outer
   endpoint cannot be x either, because its own factor already contains x.": the antecedent of
   "Its" is unclear and the order is inverted. Intended: the label of the mark's outer endpoint
   is not x (its factor already contains x), so the partner on the other factor yields a shared
   vertex outside the return, hence farther out than x. The case of a mark on w should be said.
5. C.3, "the error f_i[Z_i] - X is deterministic": it is a combination of deterministic edges
   up to o(1) in |.|_2 (X is random through the Haar bases).
6. Lemma 16 as printed in the excerpt does not restate that U, V are independent Haar and
   independent of Gamma; the proof needs both.
7. Lemma 41, proof: the recursion "for the first letter of the product" needs a cyclic rotation
   when the product starts with an edge; worth one clause.
Optional improvements
- Lemma 16: (24) is needed only for the steps before the one considered.
- Lemma 39: "also when the two edges lie inside a letter" is never used (edges meet only at a
  top-level seam in Lemma 40).
- C.3: note that v_i > 0 for all i when nu != delta_0, so the v_i = 0 branch is only X = 0.
- Lemma 40: state that no cell is met more than twice in the expectations taken, which is why
  kappa enters only through the exact identity for xi^2.

EXPOSURE:
- Files: START.md, statement.md, INITIAL.md (mine), proof/COVERAGE.md, proof/SOURCES.md,
  proof/excerpt.pdf, proof/tex/{excerpt,iteration,traces}.tex, references list in the PDF,
  proof/sources/kline-matrix-completion.pdf pages 1-12. SHA256SUMS checked: all supplied files
  unchanged; INITIAL.md matches INITIAL.sha256. No other folder, no memory files.
- Outside: one download of the public author's copy of [26] (URL from SOURCES.md) into the
  session scratchpad, text extracted with pdftotext, Theorem 5.16-5.17 read. Nothing from the
  examined files was sent to any service. No web search, no subagents, no code, no numerics.
- Earlier knowledge: as in INITIAL.md; none of this proof or of [22].

RESOURCES:
- Model: Claude Fable 5.2 (claude-fable-5-2). Effort setting: not visible to me.
- Time: Stage 1 ended 08:54 (file time); Stage 2 from then to about 09:10 wall clock.
