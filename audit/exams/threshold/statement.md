# Statement

All matrices are real. Limits are as n tends to infinity unless stated otherwise, and N = n^2.

## Setting

- S = diag(s_1, ..., s_n) with 0 <= s_i <= L for a fixed L. S is deterministic and may depend on n.
- O_S is the set of all matrices with singular values s_1, ..., s_n.
- nu_n is the uniform probability measure on the 2n numbers s_i and -s_i. Where nu appears, nu_n converges weakly to nu. Put

      d(nu) = 1 - sum over x of nu({x})^2,

  where the sum runs over the atoms of nu.
- |Z|_2 = ||Z||_F / sqrt(n).
- In Claims A, B and C, X = U S V^T with independent Haar matrices U and V in O(n), and Omega is a uniformly random set of m of the N positions, independent of X. The entries of X at these positions are revealed, and m/N tends to b.
- Algorithms are measured in real arithmetic operations, with square roots and singular value decompositions allowed.

## Claim A (recovery at and above the threshold)

If b >= d(nu), then a randomized polynomial-time algorithm that receives only n, Omega and the revealed values returns Xhat with |Xhat - X|_2 tending to 0 in probability. The same algorithm serves all S, L and b. The conclusion still holds if the revealed values X_ij are replaced by numbers Y_ij for which

      h_n = (1/max(m,1)) * sum over (i,j) in Omega of min{ 1, n (Y_ij - X_ij)^2 }   tends to 0 in probability.

The changes may depend on X, on Omega and on the random choices of the algorithm.

## Claim B (failure below the threshold)

If b < d(nu), then there is eps > 0 such that

      sup over Xhat of P{ |Xhat - X|_2 <= eps }   tends to 0.

The supremum is over all measurable functions of S, Omega, the revealed entries of X and an independent random seed.

## Claim C (missing information)

Let lambda_1 >= lambda_2 >= ... >= lambda_N be the n(n-1) numbers (s_i + s_j)/sqrt(2) and |s_i - s_j|/sqrt(2), i < j, in decreasing order, followed by n zeros. For t > 0 put

      Phi(t) = sum over j <= N of log2 max(1, lambda_j / t),     Phi_m(t) = sum over j <= m of log2 max(1, lambda_j / t).

For h > 0 let Q_h round each coordinate of a vector to the nearest multiple of h/sqrt(n), and let Q_0 be the identity. Let R X be the vector of the revealed entries, in random order. The decoder holds R and Q_h R X. Put F_h = { Z in O_S : ||R(Z - X)|| <= h sqrt(n) } and

      M(eps, h) = Phi(eps) - Phi_m( max(eps, h) ).

(C1) Let 0 <= m <= N, eps = eps_n tending to 0, 0 <= h = h_n <= 1, and T = N log2(1/eps). No limit law nu is assumed. Then the logarithm to base 2 of the least number of balls of radius eps in the norm |.|_2 that cover F_h is M(eps, h) + o(T) in probability. For every fixed eta > 0, a message of ceil(M(eps,h) + eta T) bits suffices for the decoder to return Xhat with |Xhat - X|_2 <= eps with probability tending to one. The encoder sees X and needs neither R nor the data, and the same event covers all changes of R X of Euclidean norm at most h sqrt(n). With at most M(eps,h) - eta T bits the probability of success tends to zero, for the rounded data, or for the exact data if h = 0, even if the encoder sees R and the data. Codes may depend on S and may use shared randomness that is independent of X and R.

(C2) In the setting of Claims A and B with exact data, fix an allowed failure probability in (0,1). The least number of bits that lets a decoder who knows S, Omega and the revealed entries return Xhat with |Xhat - X|_2 <= eps is

      [ max(0, d(nu) - b) + o(1) ] n^2 log2(1/eps),

where first n tends to infinity and then eps tends to 0. The encoder need not know which entries were revealed, and knowing them does not change the leading term.

(C3) Let W be X with every entry rounded to a multiple of eps/sqrt(n). In the setting of (C1), H(W) = Phi(eps) + O(N) and H(W | R, Q_h R X) = M(eps, h) + o(T), in bits.

## Claim D (Gaussian measurements)

Let X be a deterministic n x n matrix with singular values s_i in [0, L] and nu_n converging to nu. Let B be an m x N matrix of independent N(0, 1/N) entries, with m <= N and m/N tending to b. The data are B and y = B vec(X) + e.

(D1) If b >= d(nu), then one polynomial-time algorithm, which receives only n, B and y, returns Xhat with |Xhat - X|_2 tending to 0 in probability whenever (1/max(m,1)) sum_i min{1, n e_i^2} tends to 0 in probability. The errors e may depend on X and B.

(D2) If b < d(nu), then there is eps > 0 such that, even with e = 0 and S known, the supremum over Xhat of the infimum over X in O_S of P{ |Xhat - X|_2 <= eps } tends to 0. The same holds if the infimum is replaced by the average over independent Haar singular vectors.

(D3) Fix 0 < a < 1, L > 0 and ranks k_n with k_n/n tending to a. Consider deterministic n x n matrices of rank at most k_n and operator norm at most L. If b >= a(2-a), the algorithm of (D1) recovers each sequence of such matrices with vanishing error, in probability and uniformly over the class. If b < a(2-a), no method does.

## Claim E (an inequality for free convolutions)

Let nu be a symmetric law with compact support and let p_v be the density of its free convolution with the semicircle law of variance v > 0. Then

      (4 pi^2 v / 3) * integral of p_v^3   >=   sum over x of nu({x})^2,

and the inequality is strict unless nu is the point mass at 0. Moreover, let Z = X + G, where X has bounded singular values with nu_n converging to nu and G has independent N(0, v/n) entries, independent of X. Let L_q be the projection of G onto the span of the first q odd powers Z, Z Z^T Z, ..., taken in the limit of the inner product tr(Y^T Z)/n. Then lim |L_q|_2^2 / v increases to the left side as q tends to infinity.

## Claim F (fixed corruption)

(F1) Fix a sequence that satisfies the hypotheses of Claim A. For every eps > 0 there is delta > 0 such that, for the algorithm of Claim A, the supremum of P{ |Xhat - X|_2 > eps } over all measurable rules for changing the data with h_n <= delta tends to 0.

(F2) Let b > 0, let nu have second moment s^2 > 0, and let 0 < delta < 1. There is a rule that changes at most delta m of the revealed values, after which every estimator has |Xhat - X|_2^2 >= delta s^2 / 8 with probability tending to one. This holds even if b = 1 and S is known.
