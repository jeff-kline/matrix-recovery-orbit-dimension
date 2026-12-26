# Parts that the review must cover

Numbers refer to `excerpt.pdf`. Claim A is Theorem 4, Claim B is Theorem 25, Claim C is Corollary 26 and Claim D is Lemma 42. In the excerpt, z and m_j in Section 7 are the numbers called z' and m'_j in `statement.md`.

**Taken as given.** Three results of the full draft are used here and are examined separately. Check how they are used, not their proofs.

- Lemma 16 (Section 5.1 of the excerpt), for independent Haar singular vectors.
- Lemma 17 (Section 5.2).
- Lemma 38, which is not in the excerpt: for independent Haar singular vectors, a fixed number of steps of (24) with fixed odd polynomials, and fixed beta, each normalized trace of a compatible product of X, the iterates and their transposes converges in probability to a deterministic limit. The limit is a polynomial in finitely many even moments of nu and in the coefficients of the f_i, and this polynomial does not depend on nu.

The parts:

1. The definitions in Section 1 and Section 7.1: that P_s, Q_s and Psi_s depend only on X, that Theorem 4 for fixed matrices is a case of Theorem 25, the relation D_* = D when all singular values are counted, and the passage from (6) to (31) and back.
2. Lemma 27 for random singular vectors, and the examples of Section 7.3: the Hadamard case, the Walsh example, and the two examples that violate the condition.
3. Lemma 28.
4. Lemma 29 (selection): the marked positions, the two parts of the proof, the tolerances tau, R and eps/n^2, and the claim that one event serves all eps. Check that a survivor with a wrong spectrum cannot pass, and that X always passes.
5. Section 7.5: the passage to subsequences, dropping counted values whose proportion tends to zero, the choice of the numbers u_j, the projection (38) and its rank, Lemma 30 and Lemma 31.
6. Section 7.6: the division of the training set and its realization with the positions of Omega_0. Lemma 32: the entries of the normal projection as a matrix of order N, the random subspace inside its range, the use of the assumed theorem for order N = n^2, and the endpoint where the normal projection has rank fraction tending to one. Then the remark on orthogonal matrices.
7. Lemma 33: the function that turns X into (37), the filters, the comparison with a random matrix, and the use of Lemma 42.
8. Lemma 34 (spreading), with the count of terms and the constant.
9. Lemma 35: the comparison with Gaussian sums, and the hypotheses of [2, Corollary 2.2 and Lemma 2.5].
10. Lemma 36: the three rounds, the independence that each round uses, (41), (42), and the final constant 69/600.
11. Section 7.10: uniformity in X and m, why the algorithm reaches the right description, random singular vectors, and the computation of the approximate minimizers with a cost polynomial in n and log(1/eps).
12. Appendix D (Lemma 42): edges with coefficients of bounded variation when there are many distinct singular values; the class of matrices closed under products and diagonal parts; operations (i) and (ii), and that they end; the count of classes and edges for the means and for the variances; the effect of a bit that is used several times; inequality (46); the union bound; and that t_n does not depend on the singular vectors.
