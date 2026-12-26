# Statement

All matrices are real. Limits are as n tends to infinity, and N = n^2.

## Setting

- X is an n x n matrix with singular values s_1, ..., s_n >= 0 (zeros included) and a singular value decomposition X = U S V^T. The columns of U and V are u_i and v_i.
- For a singular value s of multiplicity m_s let P_s be the sum of u_i u_i^T, Q_s the sum of v_i v_i^T and Psi_s the sum of u_i v_i^T, each over all i with s_i = s.
- ||.||_max is the largest absolute value of an entry.
- Omega is a uniformly random set of m <= n^2 positions. The entries of X at these positions are revealed. X is fixed before Omega is drawn.
- z is the number of i with s_i = 0, and m_1, m_2, ... are the multiplicities of the distinct positive singular values. Put

      D = n(n-1) - z(z-1) - (1/2) sum_j m_j (m_j - 1).

**Evenly spread.** The singular vectors of X are evenly spread with constants C and mu if for every singular value s the matrices

      P_s - (m_s/n) I,   Q_s - (m_s/n) I   and, if s > 0,   Psi_s                      (6)

have no entry larger than mu/sqrt(n) in absolute value, and the fourth powers of the entries in each row and in each column add up to at most C/n.

**Isolated and counted.** For kappa > 0 a singular value is isolated if its distance from every other distinct singular value is at least kappa and it is either zero or at least kappa. Choose any set of isolated singular values and call them counted. Let z' be the multiplicity of zero if zero is counted, and z' = 0 otherwise. Let m'_1, m'_2, ... be the multiplicities of the counted positive singular values, and put

      D_* = n^2 - z'^2 - (1/2) sum_j m'_j (m'_j + 1).

**Spread for groups.** Let 𝒟(X) be the symmetric matrix of order 2n with zero diagonal blocks and off-diagonal blocks X and X^T. For an interval J let Pi_J be its spectral projection for J. The two conditions are

      || Pi_J - (rank Pi_J / 2n) I ||_max <= mu_n / sqrt(n)   for every interval J (single points included),      (31)
      for every counted s the fourth powers of the entries in each row and in each column of the matrices (6) add up to at most C/n.      (32)

## Hypothesis taken from another paper

Claims A, B and C assume the following theorem (Blanchi, Hexagon 2612.06537v1, Theorem 1.1). Its proof is not part of this examination.

> Let P be Hermitian projections of order N, with q_N = rank(P)/N tending to q in (0,1), and let eta_N be the maximum over i, j of |P_ij - q_N 1{i=j}|. Let S be a uniformly random set of indices, independent of P, of deterministic size pN + O(1) with 0 < p < 1 fixed, and let P_S be the compression of P to S. Suppose eta_N = O((log N)^(-1-eps)) for some fixed eps > 0. Then almost surely the smallest and largest eigenvalues of P_S in the open interval (0,1) converge to ( sqrt(q(1-p)) -+ sqrt(p(1-q)) )^2, and eventually the multiplicity of the eigenvalue zero is max(0, |S| - N q_N) if p is not q, and that of the eigenvalue one is max(0, |S| + N q_N - N) if p + q is not 1.

Here N runs through distinct integers, and no independence between different N is assumed.

## Claim A

Fix L, delta, C > 0 and numbers mu_n = n^{o(1)}. For each n let X be a fixed matrix with singular values s_i <= L such that any two distinct numbers among 0, s_1, ..., s_n differ by at least delta, and whose singular vectors are evenly spread with constants C and mu_n. Let m >= D + delta n^2. There is a randomized algorithm that receives only n, Omega, the revealed entries and a number eps in (0,1), takes time polynomial in n and log(1/eps), and has the following property. With probability tending to one, for every eps in (0,1) the matrix it returns is within eps of X in Frobenius norm. The same algorithm serves all X, L, delta, C and mu_n, and for given L, delta, C and mu_n the convergence is uniform in X and m.

The same holds if X = U S V^T with independent Haar matrices U and V, independent of Omega, in place of the assumption that the singular vectors are evenly spread.

Time is counted in real arithmetic operations, with square roots and singular value decompositions allowed.

## Claim B

Fix L, kappa, C > 0 and numbers mu_n = n^{o(1)}. For each n let X be a fixed matrix with singular values s_i <= L that satisfies (31) and (32), and let m >= D_* + kappa n^2. Then the same algorithm finds X in the sense of Claim A. The convergence is uniform in X and m for given L, kappa, C and mu_n.

## Claim C

Let 0 < c < L, 0 <= a < 1 and b > a(2-a) be fixed. Suppose that k singular values are positive, that these lie in [c, L], and that k/n tends to a and m/n^2 tends to b. Let X be a fixed matrix that satisfies (31) and, for the singular value zero, (32), or let X have independent Haar singular vectors. Then the same algorithm finds X in the sense of Claim A. It is told neither the rank nor c.

## Claim D

This claim does not use the hypothesis above.

For an odd polynomial f and a matrix Z with singular value decomposition Z = A diag(z_i) B^T let f[Z] = A diag(f(z_i)) B^T. Fix beta in (0,1) and odd polynomials f_0, ..., f_{T-1} and f_*. Let Gamma contain each position independently with probability beta, let P_Gamma keep the entries at the positions in Gamma and replace the others by zero, and let

      Z_0 = P_Gamma(X) / beta,     Z_{i+1} = f_i[Z_i] + P_Gamma( X - f_i[Z_i] ) / beta.

Let X be a fixed matrix with singular values s_i <= L that satisfies (31) with mu_n = n^{o(1)}. Let h be a function on the set of singular values with h(0) = 0, whose size and total variation are bounded by a constant, and put

      Y = f_*[Z_T] - sum over s > 0 of h(s) Psi_s .

Then there are numbers t_n, which depend only on n, S, beta, h and the polynomials, such that with probability tending to one the squared length of every row and of every column of Y is within o(1) of t_n, and ||Y||_max <= n^{-1/2 + o(1)}. If the singular vectors of X are independent Haar matrices, the same is true with the same numbers t_n.

## Remarks on the scope

- The statements hold for a matrix that is fixed before the positions are drawn. They do not say that one set of positions serves all matrices at once.
- No practical running time is claimed. The algorithm may try a long list of candidate programs.
