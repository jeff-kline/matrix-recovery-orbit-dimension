STAGE: PROOF-AUDIT
VERDICT: VERIFIED

CLAIM: The supplied projection lemma, for every deterministic sequence with fixed C, k/N tending to q in (0,1), and 0 <= b < q. All successive determinant ratios through m uniform draws exceed or equal (q-b)/4 with probability tending to one, hence their product has the asserted lower bound on the same event.

EVIDENCE:

1. For Q a symmetric idempotent, the squared norm of Qe_l is Q_ll. With a positive pivot, subtracting the indicated rank-one projector annihilates coordinate l and reduces rank by one. Deleting that zero row and column preserves idempotence. Gaussian elimination on each ordered prefix gives its determinant as the product of the corresponding pivots, inductively while earlier pivots are positive. A simultaneous row and column permutation does not change it. After N-j draws the remaining rank is k-N+j. Dividing by j and then updating to j-1 gives both formulas in the proof. Up to draw m, j >= N-m and a >= (k-m)/N >= 2 gamma eventually. Thus there is no failed division before stopping, and the conditional draw is uniform over live labels.

2. The artificial deleted diagonal error adds a nonnegative term to the next potential. The deleted off-diagonal values become exactly zero even for l=i or h. Summing increments over all l gives -Q diag(1/Q_ll) Q = -Q/a + E before the diagonal exclusions. Excluding l=i on the diagonal adds Q_ii, and the j-1 shifts add 1-a. The constant terms cancel when substituting Q_ii=a+u_i. Both drift identities follow.

3. For t=8,10, summing columnwise gives entry power sum at most the sum of (E^T E)_{hh}^{t/2}. Applying Jensen with squared eigenvector coordinates as weights bounds this by tr((E^T E)^{t/2}). Multiplication on each side by a projection is contractive in Schatten norm. Each reciprocal difference is bounded by |u_l|/(2 gamma^2), so the tth power sum is O(Y). Young's inequality applied to |x|^{t-1}|E_ih| and the bounded coefficients of the direct drift give O(H/j) in total.

4. The Taylor estimate follows by binomial expansion, bounding intermediate terms separately on |v| <= |x| and its complement. In the diagonal remainder the shift contributes at most a constant times j^{-2} sum |u_i|^{r-2} + j^{1-r}. Splitting at |u_i|=j^{-1/2} gives O(Y/j+j^{-r/2}). For the random part, before division by j, Young bounds |u_i|^{r-2}|Q_il|^4 by |Q_il|^2 times a constant times (|u_i|^r+|Q_il|^r). Row square sums are at most one, r+2=s, and 2r>=s with entries of modulus at most one. This costs O(Y+Z) over i distinct from l.

5. In the off-diagonal pure power, either i differs from l or h differs from l. In each case the sum over the other index costs at most one by the column square sum. This yields 2Z. For the mixed term with l distinct from i, Young leaves |Q_hl|^2 multiplying a constant times (|Q_ih|^s+|Q_il|^s). Sum over l in the first term and h in the second. Both cost at most Z, including l=h. Swapping i,h maps l=i to a subset of the already bounded terms. Restoring the uniform factor 1/j yields the stated recurrence.

6. Freezing keeps H unchanged, so the recurrence extends to stopped histories. Initially Y=O(N^{-3/5}) and Z=O(N^{-8/5} k)=O(N^{-3/5}). The sum of 1/j over the draws is bounded since b<1, and the additive errors sum to O(N^{-3}). A first threshold crossing, including at the last state, leaves H at least gamma^8. Markov thus bounds the probability of any crossing by O(N^{-3/5}). On the complement each selected diagonal exceeds gamma. This also handles sublinear m and the empty product.

COVERAGE: All steps of the supplied lemma checked. Nonvacuity follows from the Fourier example in the initial report. Select each pair of conjugate nonreal frequencies independently with probability q, omitting the at most two exceptional frequencies. The real projection has diagonal exactly rank/N, expected off-diagonal O(1/N), and each entry is a sum of independent terms of range at most 2/N. Hoeffding and a union bound give simultaneous deviations O(sqrt(log N/N)) for some realization at each large N. Choosing one per N suffices.

DEPENDENCIES: Standard finite-dimensional linear algebra, scalar inequalities and probability only. The attribution to earlier notes plays no role in the proof. No priority, application or external source review.

ERRATA: None required.

EXPOSURE: pivot-proof.tex SHA-256 67d40a4e42ac25ce66691481eab96ca5ddb82efba777840af1f87cb151d9fc46. Prior isolated packet pivots.md SHA-256 85df4bbd5bbfe62cec173e075409c882b2d3d2a8ae2ad40850640ddd7f93886d and pivot-initial.md SHA-256 3ae41de2c38a77e88cce38402d291a1981c11d74220b15e516288514a7fa419a. No other review or source exposure.

RESOURCES: Stage 2 allocation 150 wall seconds and 1 local CPU second for file handling. Proof read and hash reported 0.1 wall seconds, CPU unmetered. Analytical review only, no experiments or enumeration.
