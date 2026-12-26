# Statement

All matrices are real.

## Setting

- S = diag(s_1, ..., s_n) is any deterministic matrix with s_i >= 0. It may depend on n in any way. No bound on the s_i is assumed, and distinct s_i may be arbitrarily close.
- U and V are independent, uniformly distributed (Haar) on the orthogonal group O(n), and X = U S V^T.
- O_S = { U S V^T : U, V in O(n) } is the set of all matrices with singular values s_1, ..., s_n.
- Omega is a uniformly random set of m of the n^2 positions, independent of X. The entries of X at the positions in Omega are revealed.
- z is the number of i with s_i = 0, and m_1, m_2, ... are the multiplicities of the distinct positive values among the s_i. Put

      D = n(n-1) - z(z-1) - (1/2) sum_j m_j (m_j - 1).

## Claim A

(a) If m < D, then every measurable function of S, Omega, the revealed entries and an independent random seed equals X with probability zero.

(b) Fix delta > 0. For each n let S be as above and let D + delta n^2 <= m <= n^2. Then, with probability tending to one as n tends to infinity, X is the only matrix in O_S that has the revealed entries.

For S = I this says that a uniformly random orthogonal matrix is determined, among all orthogonal matrices, by a random set of (1/2 + delta) n^2 of its entries, with probability tending to one.

## Claim B

Let C, c > 0 be fixed. Let P be an orthogonal projection of order N and rank r such that

    max over i, j of | P_ij - (r/N) 1{i = j} |  <=  C N^{-1/5}.

Choose k indices one at a time, uniformly without replacement, where r - k >= c N. Then, except with probability O(N^{-11/5}) with a constant that depends only on C and c, the ratio of each principal minor of P along these indices to the preceding one is at least c/2. In particular the compression of P to the chosen coordinates is positive definite.

## Claim C

Let H be a real Hadamard matrix of order n, fixed for each n in a sequence of orders, and let X = H / sqrt(n). Fix delta > 0. With probability tending to one, a uniformly random set of at least (1/2 + delta) n^2 entries determines X locally among orthogonal matrices: some neighborhood of X contains no other orthogonal matrix with the same revealed entries.

## Remarks on the scope

- Claim A(b) concerns uniqueness. It gives no algorithm and no stability.
- Claim A(b) is a statement about random X. It does not say that a given matrix is determined.
