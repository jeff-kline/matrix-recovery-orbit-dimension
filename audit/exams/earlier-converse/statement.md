# Isolated claim, v1

For each n let S_n be a known deterministic nonnegative diagonal n by n real matrix with uniformly bounded operator norm. The measures assigning mass 1/(2n) at each of the positive and negative copies of every diagonal entry (including copies of zero) converge weakly to nu. Set d(nu) = 1 minus the sum of the squared atom masses of nu. Take independent Haar orthogonal U,V and X = U S_n V^T. Observe the exact labeled values of a uniform m_n-subset of the n^2 coordinates, independently chosen, with m_n/n^2 tending to b < d(nu).

Claim. There exists a constant epsilon>0 such that the supremum over all measurable estimators given S_n, the locations and values, with independent randomization allowed, of the probability that Frobenius error is at most epsilon sqrt(n) tends to zero. No computational or finite precision restriction on the estimators.

Permitted external hypothesis. If a real orthogonal projection P of size N has rank fraction tending to q in (0,1) and max entrywise error from (rank(P)/N) I is O(N^{-alpha}) for a fixed alpha>0, then its uniform independent principal compression of size floor(pN) for fixed 0<p<q has least eigenvalue bounded below by a positive constant with high probability. This is a special case of Blanchi Theorem 1.1 including absence of zeros. Deterministic sequences suffice.
