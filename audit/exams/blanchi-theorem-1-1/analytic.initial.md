STAGE: INITIAL
REVISION: 1, analytic axis
VERDICT: NOT-BROKEN

EVIDENCE
For r=q_N N and m retained, the coordinate space meets the kernel and image in dimensions ≥(m−r)_+ and ≥(m+r−N)_+. The opposite projection swaps these. A critical equality p=q or p+q=1 puts the corresponding edge at 0 or 1 and precludes a fixed separation argument there. Edge statements must refer to eigenvalues after dropping forced copies. The compressed eigenvalues are in [0,1] by the Rayleigh quotient.

Independently reconstruct a candidate transform by deleting tN coordinates, t=1−p. The trace per original dimension of the Cauchy resolvent initially equals F(z)=(z+q−1)/[z(z−1)]. The determinant cofactor identity adds a logarithmic derivative of a diagonal entry on deletion. Replacing that entry by the normalized trace predicts constant F along w=z−t/F(z). Then p z²−(1−q−t+w)z+(1−q)w=0 has discriminant w²−2(q+p−2pq)w+(p−q)² giving the stated edges. The branch at infinity must satisfy z~w/p. This is a consistency test only. Uniform control of errors, especially near poles, remains necessary.

Nonvacuity at density 1/2 follows along N=2n from projection [I,U;U*,I]/2 with normalized Fourier U. Odd orders may use a rectangular column isometry from an (n+1)-Fourier matrix with one column deleted and lower diagonal block U U*/2, giving O(1/n) diagonal error there. Block counterexample pressure comes from duplicated small projections. Each row forces sum of squared off-diagonals Pii(1−Pii)≈q(1−q), requiring support much larger than log² N. That frustrates simple all-or-nothing selection of an entire block with summably small probabilities. Tensor projections have rank density (1−k/n)², diagonal products and off-diagonal entries bounded by maximum off-diagonal entry of a factor. Conditional uniform sampling and sufficiently strong concentration of both factors are needed.

COVERAGE: algebraic consistency and obstruction probes only. No verification of a.s. convergence, rigidity or concentration.
DEPENDENCIES: no outside theorem invoked beyond elementary identities.
EXPOSURE: coordinator's initial statement and axis brief including requested topics, global instructions, installed cold-examiner SKILL.md, working directory path and exam directory existence. No proof or other review.
RESOURCES: single core text tools, first two calls combined <0.2 s observed wall plus writing and digest, CPU not separately measured. Allocation 5 s CPU and 70 s wall. No enumeration or experiments.
