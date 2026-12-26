# Statement

All matrices are real. Limits are as n tends to infinity.

## Setting

- S = diag(s_1, ..., s_n) with 0 <= s_i <= L for a fixed L. S is deterministic and may depend on n.
- U and V are independent, uniformly distributed (Haar) on the orthogonal group O(n), and X = U S V^T.
- nu_n is the uniform probability measure on the 2n numbers s_i and -s_i. Assume that nu_n converges weakly to a law nu. Write m_j(nu) for the j-th moment of nu.
- |Z|_2 = ||Z||_F / sqrt(n), and <Y, Z>_n = tr(Y^T Z) / n.
- For an odd polynomial f and a matrix Z with singular value decomposition Z = A diag(z_i) B^T, f[Z] = A diag(f(z_i)) B^T. For f(z) = z^3 this is Z Z^T Z.
- Fix beta in (0,1). The set Gamma contains each of the n^2 positions independently with probability beta, and it is independent of X. P_Gamma keeps the entries at the positions in Gamma and replaces the others by zero. Put omega^2 = (1 - beta) / beta.

The iteration uses the same set Gamma at every step:

    Z_0 = P_Gamma(X) / beta,
    Z_{i+1} = f_i[Z_i] + P_Gamma( X - f_i[Z_i] ) / beta.

The **reference model at variance v** is Z = X + G, where G is independent of X and has independent N(0, v/n) entries.

A **compatible product** is a product of an even number of factors, taken alternately from a list of matrices and from the list of their transposes, such as X^T Z_i Z_i^T Z_i. Its normalized trace is n^{-1} times its trace.

## Claim A

Let f_0, f_1, ... be fixed odd polynomials, not depending on n. Put v_0 = omega^2 m_2(nu). Suppose that for each i, in the reference model at variance v_i,

    < f_i[Z] - X, G >_n  tends to 0,   and   v_{i+1} = omega^2 lim | f_i[Z] - X |_2^2 .

Then for each fixed i the normalized trace of every compatible product of the matrices X and Z_i converges in probability, and the limit is the one for the same product of X and Z in the reference model at variance v_i. In particular |Z_i - X|_2^2 tends to v_i in probability.

## Claim B

For arbitrary fixed odd polynomials f_0, f_1, ... (without the two conditions of Claim A) and fixed beta, the normalized trace of every compatible product of X and any of the iterates Z_0, Z_1, ... converges in probability to a deterministic limit. The limit is a polynomial in finitely many even moments of nu and in the coefficients of the f_i.

## Remarks on the scope

- No rate of convergence is claimed.
- nu may have atoms, a continuous part, or both, and zero may be a singular value of positive proportion.
- The distinct singular values may merge as n grows; only the weak limit nu enters.
