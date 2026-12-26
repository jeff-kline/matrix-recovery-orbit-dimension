STAGE: INITIAL
VERDICT: NOT-BROKEN

EVIDENCE: For nonvacuity take N=2n and P=[I U; U^T I]/2 with U an orthogonal discrete sine transform (entries sqrt(2/(n+1)) sin(ij pi/(n+1))). For odd N=2n+1 one may take a real Fourier projection onto complete frequency pairs of a random half-density subset. Each entry error is a sum of independent centered terms bounded by 2/N, so a union bound with Hoeffding gives existence at order sqrt(log N/N), with rank fraction tending to 1/2. The same Fourier construction works at general fixed q by Bernoulli(q) selection.

The apparent risk is coherent growth of the off-diagonal entries under pivoting. For surviving indices i,j the update is -Pik Pkj/Pkk in the current residual projection, with pivot k. A bound on a single pair's variance by the maximum squared error alone looks expensive after taking a union bound. A possible remedy is summing even powers p>10 over all entries. For off-diagonal errors x, the second-order terms |xij|^(p-2) xik² xjk² are bounded by ((1-2/p)|xij|^p+(2/p)|xik|^p)xjk². Summing exploits the row squared-norm bound in either term. This suggests coherence need not force a failure. Block examples with isolated tiny dependent sets face the initial entry constraint, since Gershgorin ensures independence on every set of size o(N^(1/5)). Empty prefixes and b=0 give no immediate contradiction.

COVERAGE: Checked nonvacuity, small sets, pivot mechanism and one potential moment obstruction. Full drift, stopping and uniform tail estimates unchecked. No proof reviewed.
DEPENDENCIES: Standard Fourier orthogonality, Hoeffding inequality, Gershgorin, Schur complements and weighted AM-GM. No spectral edge input.
EXPOSURE: Supplied pivots.md and installed cold-examiner/SKILL.md only, with task instructions. Shell file handling and SHA-256 only. No outside material.
RESOURCES: Allocation 70 wall seconds and 1 local CPU second for file handling. Initial read 0.1 wall seconds, CPU unmetered. No numerical experiment or enumeration.
