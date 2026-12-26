# Route to the title theorem in Lean (PROPOSED, not approved, not checked by a second reader)

Written by Claude, 26 December 2026. Paper source: exact.tex, Section 4.2 ("The idea in the orthogonal case") and the closing remark of Section 4.

**Target (Theorem 3(b) with S = I).** For every d > 0: if X is Haar distributed on O(n) and W is an independent uniform set of m >= (1/2 + d) n^2 positions, then with probability tending to one X is the only orthogonal matrix that agrees with X on W.

This case needs neither the two rotations of Section 4.5 nor the signs of Section 4.6. Those serve general singular values.

## Step 1. Fixed flat matrices (uses Lemma 9)

X orthogonal, |X_ij|^2 <= C n^(-2/5). Normal projection B(H) = (H + X H^T X)/2, with matrix elements (1_{(i,j)=(k,l)} + X_il X_kj)/2, rank n(n+1)/2 (trace). Take k = n^2 - m missing positions; r - k >= d n^2. Lemma 9 gives a positive definite compression to the missing positions except with probability O(n^(-22/5)). Ordered choices pass to sets because every set of size k has k! orders.

Codex's finite argument (26 Dec), checked by me by hand: if Y = X + H is orthogonal, then B(H) = -X H^T H / 2, so |B(H)| <= |H|^2 / 2. Positive definiteness gives |B(H)| >= a |H|, so every other completion has |Y - X| >= 2a. Addition: the eigenvalues of the compression are at most 1, so a >= det >= (d/2)^k, which makes the separation explicit.

## Step 2. The same after two rows are deleted

A = X without rows i, j, so A A^T = I. Projection P_A(M) = (M A^T + A M^T) A / 2, elements (1_{i=k} (A^T A)_jl + A_il A_kj)/2, rank (n-2)(n-1)/2, order N = (n-2) n. The entries are within O(max X^2 + 1/n) of (r/N) I. The number of missing positions that fall in the remaining rows is random; condition on the positions that fall in the deleted rows. Union over the pairs of rows: total failure O(n^2 n^(-22/5)).
If A' = A + M also has orthonormal rows, then P_A(M) = -M M^T A / 2, so the argument of Step 1 applies.

L(W, Z) denotes: for every pair i, j, a skew B for which B Z vanishes on W outside rows i, j has B Z = 0 outside rows i, j. Equivalent to positive definiteness of the compressions of P at Z.

## Step 3. Haar entries are flat

E X_11^8 <= C / n^4 from invariance under rotations of two coordinates and sum X_1j^2 = 1. Union over n^2 entries gives max |X_ij|^2 <= n^(-2/5) with probability tending to one. So L(W, X) holds with probability tending to one over (W, X).

## Step 4. Null sets on O(n)

* Charts: Z = E c(A), c(A) = 2 (I + A)^(-1) - I, A skew, E a diagonal sign matrix. They cover O(n) (a polynomial that is affine in each sign and has leading term prod e_i does not vanish at all sign vectors).
* A set that is Lebesgue null in every chart is Haar null: Fubini with a finite measure equivalent to Lebesgue measure in the charts, and smooth changes of chart.
* A nonzero polynomial has a null zero set (induction on the number of variables).
* For fixed W, L(W, Z) says that a product of Gram determinants, a polynomial in the entries of Z, is not zero. It does not change if Z is multiplied on the left by E. So for fixed W it fails almost everywhere or almost nowhere. With Step 3, for all but o(1) of the sets W it holds for almost every Z.

## Step 5. All alternatives are regular

Fix such a W. The set Z0 where L(W, .) fails is null. At almost every X some D of the revealed entries are local coordinates. These D entries, as a map between spaces of dimension D, send Z0 to a null set (Mathlib: addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero), and the preimage of a null set under a map with invertible derivative is null. So for almost every X every orthogonal Y with the same revealed entries satisfies L(W, Y). No analytic branches are needed.

## Step 6. One rotation

Fix a missing (i, l), a row j with (j, l) revealed, and a column k with (i, k) and (j, k) revealed. Rotate rows i, j of X by an angle t. Suppose Y(t) is an alternative that satisfies L and differs from X(t) at (i, l).
* The rows of Y(t) other than i, j form an isolated point (Step 2) of a fixed subset of a Euclidean space. A subset of a separable metric space has countably many isolated points, so they take countably many values.
* For each value, rows i, j of Y(t) are G C' with G in O(2) and C' fixed. Agreement in column k gives R(t)^(-1) G C'_k = C_k, which is not zero, so H = R(t)^(-1) G has at most two values.
* Agreement at (j, l) and disagreement at (i, l) say that one coordinate of R(t) (H C'_l - C_l) vanishes and the vector does not. That happens for finitely many t.
So the bad angles are countable. The bad set in X is a countable union of closed sets, hence measurable, and Haar measure is invariant under the rotation, so by Fubini it is null.

## Step 7. The positions

With probability tending to one every missing (i, l) has such j and k. Only this bound is needed: f given positions are all missing with probability at most (fraction missing)^f <= 2^(-f). Apply it to rows and columns with fewer than n/10 revealed entries and to empty rectangles.

## What Mathlib v4.36.0 has (searched by name, 26 Dec)

Found: null images under differentiable maps, change of variables, inverse function theorem, countability of discrete subsets, Fubini, topological group structure on the unitary group.
Not found by these searches: null zero sets of polynomials in several variables, the Cayley transform of a matrix. No Haar code for O(n) in the earlier release repositories searched.

## Not covered

Theorem 3 for general singular values, Theorem 3(a), and every algorithmic theorem.
